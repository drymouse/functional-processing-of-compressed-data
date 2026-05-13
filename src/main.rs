use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    hash::Hash,
    mem::replace,
};

use itertools::Itertools;

type VarId = usize;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Term {
    Const(VarId),
    Var(VarId),
    Lambda(VarId, Box<Self>),
    App(Box<Self>, Box<Self>),
    // Bottom,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct HORS {
    sigma: Vec<usize>,
    toplevel: Vec<(usize, HORSTerm)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum HORSTerm {
    App(VarId, Vec<Self>),
    Var(VarId),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum TypedHORSTerm {
    App(VarId, BTreeSet<RefineInterTy>, Vec<Self>),
    Var(VarId, BTreeSet<RefineInterTy>),
}

use HORSTerm::*;

// use Term::*;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum InterTy {
    Base,
    Func(BTreeSet<InterTy>, Box<InterTy>),
    // Top,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum RefineInterTy {
    Base(usize),
    Func(BTreeSet<RefineInterTy>, Box<RefineInterTy>),
    // Top,
}

use RefineInterTy as RIT;

fn type_match(ty1: &RefineInterTy, ty2: &RefineInterTy) -> bool {
    ty1 == ty2
}

type TyEnv<T> = BTreeMap<VarId, BTreeSet<T>>;

fn add_env<T>(env: &mut TyEnv<T>, id: VarId, ty: T)
where
    T: Clone + PartialEq + Eq + PartialOrd + Ord,
{
    if let Some(c) = env.get_mut(&id) {
        c.insert(ty);
    } else {
        env.insert(id, BTreeSet::from([ty]));
    }
}

#[derive(Debug, Clone)]
struct Automaton {
    sigma: Vec<usize>,
    state_num: usize,
    delta: HashMap<(usize, VarId), Vec<Vec<Option<usize>>>>,
}

#[derive(Debug, Clone)]
struct Transducer {
    sigma: Vec<usize>,
    state_num: usize,
    theta: HashMap<(usize, VarId), (Vec<Vec<Option<usize>>>, Term)>,
}

impl Transducer {
    fn transduce_with_type(&self, prog: HORS, env: TyEnv<RefineInterTy>) -> Result<Term, ()> {
        let mut inner = TransduceInner::new(&self, prog, env);
        inner.transduce()
    }
}
struct TransduceInner<'a> {
    transducer: &'a Transducer,
    prog: HORS,
    env: TyEnv<RefineInterTy>,
    newids: HashMap<(VarId, RefineInterTy), VarId>,
    cache: HashMap<(VarId, RefineInterTy), Term>,
    id_top: usize,
}

impl<'a> TransduceInner<'a> {
    fn new(transducer: &'a Transducer, prog: HORS, env: TyEnv<RefineInterTy>) -> Self {
        Self {
            transducer,
            prog,
            env,
            newids: HashMap::new(),
            cache: HashMap::new(),
            id_top: transducer.sigma.len(),
        }
    }

    fn transduce(&mut self) -> Result<Term, ()> {
        let term = replace(
            &mut self.prog.toplevel.get_mut(0).unwrap().1,
            HORSTerm::Var(0),
        );
        self.transsub(term, &RIT::Base(0))
    }

    fn transsub(&mut self, term: HORSTerm, ty: &RefineInterTy) -> Result<Term, ()> {
        match term {
            Var(id) => {
                let eid = id & 0xfff;
                match id >> 16 {
                    0 => {
                        // tree constuctor
                        let k = self.transducer.sigma[id];
                        let mut iter = TypeIter::new(ty);
                        match iter.next_nth(k) {
                            Ok(RefineInterTy::Base(q)) => {
                                if let Some((children, n)) = self.transducer.theta.get(&(*q, id)) {
                                    for child in children {
                                        if Self::children_match(ty, child) {
                                            return Ok(n.clone());
                                        }
                                    }
                                }
                                Err(())
                            }
                            _ => Err(()),
                        }
                    }
                    1 => {
                        // non-terminal
                        // CLONE POLICE
                        if let Some(n) = self.cache.get(&(id, ty.clone())) {
                            return Ok(n.clone());
                        }
                        let res = self.trans_nonterm(eid, ty)?;
                        self.cache.insert((id, ty.clone()), res.clone());
                        Ok(res)
                    }
                    _ => {
                        // argument
                        // CLONE POLICE
                        if let Some(nid) = self.newids.get(&(id, ty.clone())) {
                            Ok(Term::Var(*nid))
                        } else {
                            Err(())
                        }
                    }
                }
            }
            App(id, args) => {
                // 型付けをしていく
                let Some(interty) = self.env.get(&id) else {
                    return Err(());
                };

                'outer: for ity in interty.clone() {
                    // ity: 関数部分の型の候補
                    if let Ok(ty2) = TypeIter::new(&ity).next_nth(args.len()) {
                        // ty2: idの型から見れば、termの型はこうなるはず
                        // 返り値の型が一致するかどうか
                        if type_match(ty, ty2) {
                            let mut iter = TypeIter::new(&ity);
                            let mut nterms = Vec::new();
                            for arg in &args {
                                let Some(ats) = iter.next() else {
                                    continue 'outer;
                                };
                                // ats: 引数の型
                                for at in ats {
                                    if let Ok(nterm) = self.transsub(arg.clone(), at) {
                                        nterms.push(nterm);
                                    } else {
                                        continue 'outer;
                                    }
                                }
                            }
                            if let Ok(fterm) = self.transsub(Var(id), &ity) {
                                let res = nterms
                                    .into_iter()
                                    .fold(fterm, |f, x| Term::App(Box::new(f), Box::new(x)));
                                return Ok(res);
                            } else {
                                return Err(());
                            }
                        }
                    }
                }
                Err(())
            }
        }
    }

    fn trans_nonterm(&mut self, id: VarId, ty: &RefineInterTy) -> Result<Term, ()> {
        let mut iter = TypeIter::new(ty);
        let (k, term) = self.prog.toplevel[id].clone();
        for i in 0..k {
            let argid = i + ((id + 2) << 16);
            let t = iter.next().unwrap();
            t.iter().for_each(|t| {
                self.newids.insert((argid, t.clone()), self.id_top);
                self.id_top += 1;
            });
            self.env.insert(argid, t.clone());
        }
        let mut res = self.transsub(term, iter.rest())?;

        for i in (0..k).rev() {
            let argid = i + ((id + 2) << 16);
            if let Some(interty) = self.env.remove(&argid) {
                res = interty.into_iter().rev().try_fold(res, |acc, t| {
                    if let Some(nid) = self.newids.get(&(argid, t)) {
                        Ok(Term::Lambda(*nid, Box::new(acc)))
                    } else {
                        Err(())
                    }
                })?;
            }
        }

        Ok(res)
    }

    fn children_match(ty: &RefineInterTy, child: &[Option<usize>]) -> bool {
        let mut iter = TypeIter::new(ty);
        for c in child {
            if let Some(q) = c {
                if let Some(at) = iter.next() {
                    if !at.contains(&RefineInterTy::Base(*q)) {
                        return false;
                    }
                } else {
                    unreachable!()
                }
            }
        }
        true
    }
}

struct TypeIter<'a> {
    ty: &'a RefineInterTy,
}

impl<'a> TypeIter<'a> {
    fn new(ty: &'a RefineInterTy) -> Self {
        Self { ty }
    }

    fn next(&mut self) -> Option<&'a BTreeSet<RefineInterTy>> {
        match self.ty {
            RefineInterTy::Base(_) => None,
            RefineInterTy::Func(at, rt) => {
                self.ty = rt.as_ref();
                Some(at)
            }
        }
    }

    fn next_nth(&mut self, n: usize) -> Result<&'a RefineInterTy, ()> {
        for _ in 0..n {
            if self.next().is_none() {
                return Err(());
            };
        }
        Ok(self.rest())
    }

    fn rest(&self) -> &'a RefineInterTy {
        self.ty
    }
}

fn main() {
    println!("Hello, world!");
    let sigma = vec![1, 1, 0, 1]; // a, b, e, s

    let scheme = HORS {
        sigma: sigma.clone(),
        toplevel: vec![
            (0, App(0x10001, vec![Var(0x10002), Var(2)])),
            (2, App(0x30000, vec![App(0x30000, vec![Var(0x30001)])])),
            (1, App(0, vec![App(1, vec![Var(0x40000)])])),
        ],
    };

    let transducer = Transducer {
        sigma: sigma.clone(),
        state_num: 2,
        theta: HashMap::from([
            ((0, 0), (vec![vec![Some(0)]], Term::Const(3))),
            ((1, 0), (vec![vec![]], Term::Const(2))),
            (
                (0, 1),
                (vec![vec![Some(1)]], Term::Lambda(3, Box::new(Term::Var(3)))),
            ),
            ((1, 1), (vec![vec![Some(1)]], Term::Const(3))),
        ]),
    };

    let tyenv: TyEnv<RIT> = BTreeMap::from([
        (
            0,
            BTreeSet::from([
                RIT::Func(BTreeSet::from([RIT::Base(0)]), Box::new(RIT::Base(0))),
                RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(1))),
            ]),
        ), // a
        (
            1,
            BTreeSet::from([
                RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(0))),
                RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(1))),
            ]),
        ), // b
        (2, BTreeSet::from([])),                   // e
        (3, BTreeSet::from([])),                   // s
        (0x10000, BTreeSet::from([RIT::Base(0)])), // S
        (
            0x10001,
            BTreeSet::from([RIT::Func(
                BTreeSet::from([
                    RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(0))),
                    RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(1))),
                ]),
                Box::new(RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(0)))),
            )]),
        ), // A
        (
            0x10002,
            BTreeSet::from([
                RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(0))),
                RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(1))),
            ]),
        ), // B
    ]);

    let res = transducer.transduce_with_type(scheme, tyenv);
    println!("boss: {res:?}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test() {
        // let scheme = HORS {
        //     sigma: vec![1, 0],
        //     toplevel: vec![
        //         (0, App(Box::new(NonTerm(1)), vec![NonTerm(2)])),
        //         (1, App(Box::new(Arg(0)), vec![Arg(0), Const(0), Const(1)])),
        //         (
        //             2,
        //         ),
        //             App(Box::new(Arg(0)), vec![App(Box::new(Arg(0)), vec![Arg(1)])]),
        //     ],
        // };

        let scheme = HORS {
            sigma: vec![1, 0],
            toplevel: vec![
                (0, App(0x10001, vec![Var(1), Var(2)])),
                (
                    2,
                    App(
                        0,
                        vec![
                            App(0x20000, vec![Var(0x20001)]),
                            App(
                                0x10001,
                                vec![Var(0x20000), App(0x20000, vec![Var(0x20001)])],
                            ),
                        ],
                    ),
                ),
            ],
        };

        let automaton = Automaton {
            sigma: vec![2, 1, 0],
            state_num: 2,
            delta: HashMap::from([
                ((0, 0), vec![vec![Some(0), Some(0)]]),
                ((0, 1), vec![vec![Some(1)]]),
                ((1, 1), vec![vec![Some(1)]]),
                ((0, 2), vec![vec![]]),
                ((1, 2), vec![vec![]]),
            ]),
        };
    }

    #[test]
    fn test_boss() {
        let sigma = vec![1, 1, 0, 1]; // a, b, e, s

        let scheme = HORS {
            sigma: sigma.clone(),
            toplevel: vec![
                (0, App(0x10001, vec![Var(0x10002), Var(2)])),
                (2, App(0x30000, vec![App(0x30000, vec![Var(0x30001)])])),
                (1, App(0, vec![App(1, vec![Var(0x40000)])])),
            ],
        };

        let transducer = Transducer {
            sigma: sigma.clone(),
            state_num: 2,
            theta: HashMap::from([
                ((0, 0), (vec![vec![Some(0)]], Term::Const(3))),
                ((1, 0), (vec![vec![]], Term::Const(2))),
                (
                    (0, 1),
                    (vec![vec![Some(1)]], Term::Lambda(3, Box::new(Term::Var(3)))),
                ),
                ((1, 1), (vec![vec![Some(1)]], Term::Const(3))),
            ]),
        };

        let tyenv: TyEnv<RIT> = BTreeMap::from([
            (
                0,
                BTreeSet::from([
                    RIT::Func(BTreeSet::from([RIT::Base(0)]), Box::new(RIT::Base(0))),
                    RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(1))),
                ]),
            ), // a
            (
                1,
                BTreeSet::from([
                    RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(0))),
                    RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(1))),
                ]),
            ), // b
            (2, BTreeSet::from([])),                   // e
            (3, BTreeSet::from([])),                   // s
            (0x10000, BTreeSet::from([RIT::Base(0)])), // S
            (
                0x10001,
                BTreeSet::from([RIT::Func(
                    BTreeSet::from([
                        RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(0))),
                        RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(1))),
                    ]),
                    Box::new(RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(0)))),
                )]),
            ), // A
            (
                0x10002,
                BTreeSet::from([
                    RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(0))),
                    RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(1))),
                ]),
            ), // B
        ]);

        let res = transducer.transduce_with_type(scheme, tyenv);
        println!("boss: {res:?}")
    }

    #[test]
    fn test_simplest() {
        let sigma = vec![1, 1, 0]; // a, b, e

        let scheme = HORS {
            sigma: sigma.clone(),
            toplevel: vec![(0, Var(2))],
        };

        let transducer = Transducer {
            sigma: sigma.clone(),
            state_num: 1,
            theta: HashMap::from([((0, 2), (vec![vec![]], Term::Const(2)))]),
        };

        let tyenv: TyEnv<RIT> = BTreeMap::from([
            (2, BTreeSet::from([RIT::Base(0)])),       // e
            (0x10000, BTreeSet::from([RIT::Base(0)])), // S
        ]);

        let res = transducer.transduce_with_type(scheme, tyenv);
        println!("simplest: {res:?}")
    }

    #[test]
    fn test_simple() {
        let sigma = vec![1, 1, 0, 1]; // a, b, e, s

        let scheme = HORS {
            sigma: sigma.clone(),
            toplevel: vec![(0, App(1, vec![App(0, vec![Var(2)])]))],
        };

        let transducer = Transducer {
            sigma: sigma.clone(),
            state_num: 2,
            theta: HashMap::from([
                ((0, 0), (vec![vec![Some(0)]], Term::Const(3))),
                ((1, 0), (vec![vec![]], Term::Const(2))),
                (
                    (0, 1),
                    (vec![vec![Some(1)]], Term::Lambda(3, Box::new(Term::Var(3)))),
                ),
                ((1, 1), (vec![vec![Some(1)]], Term::Const(3))),
            ]),
        };

        let tyenv: TyEnv<RIT> = BTreeMap::from([
            (
                0,
                BTreeSet::from([
                    RIT::Func(BTreeSet::from([RIT::Base(0)]), Box::new(RIT::Base(0))),
                    RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(1))),
                ]),
            ), // a
            (
                1,
                BTreeSet::from([
                    RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(0))),
                    RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(1))),
                ]),
            ), // b
            (2, BTreeSet::from([])),                   // e
            (3, BTreeSet::from([])),                   // s
            (0x10000, BTreeSet::from([RIT::Base(0)])), // S
        ]);

        let res = transducer.transduce_with_type(scheme, tyenv);
        println!("simple: {res:?}")
    }

    #[test]
    fn test_mid() {
        let sigma = vec![2, 1, 0]; // a, b, e

        let scheme = HORS {
            sigma: sigma.clone(),
            toplevel: vec![
                (0, App(0x10001, vec![App(1, vec![Var(2)])])),
                (1, App(0, vec![Var(0x30000), Var(0x30000)])),
            ],
        };

        let transducer = Transducer {
            sigma: sigma.clone(),
            state_num: 2,
            theta: HashMap::from([
                ((0, 0), (vec![vec![Some(1), Some(1)]], Term::Const(1))), // q0, a
                ((1, 0), (vec![vec![Some(1), Some(1)]], Term::Const(1))),
                (
                    (0, 1), // q0, b
                    (vec![vec![Some(1)]], Term::Lambda(3, Box::new(Term::Var(3)))),
                ),
                ((1, 1), (vec![vec![Some(1)]], Term::Const(3))),
            ]),
        };

        let tyenv: TyEnv<RIT> = BTreeMap::from([
            (
                0,
                BTreeSet::from([
                    RIT::Func(BTreeSet::from([RIT::Base(0)]), Box::new(RIT::Base(0))),
                    RIT::Func(BTreeSet::from([]), Box::new(RIT::Base(1))),
                ]),
            ), // a
            (
                1,
                BTreeSet::from([
                    RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(0))),
                    RIT::Func(BTreeSet::from([RIT::Base(1)]), Box::new(RIT::Base(1))),
                ]),
            ), // b
            (2, BTreeSet::from([])),                   // e
            (3, BTreeSet::from([])),                   // s
            (0x10000, BTreeSet::from([RIT::Base(0)])), // S
        ]);

        let res = transducer.transduce_with_type(scheme, tyenv);
        println!("mid: {res:?}")
    }
}
