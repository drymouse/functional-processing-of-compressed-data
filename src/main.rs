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

use HORSTerm::*;

// use Term::*;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum InterTy {
    Base,
    Func(BTreeSet<InterTy>, Box<InterTy>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum RefineInterTy {
    Base(usize),
    Func(BTreeSet<RefineInterTy>, Box<RefineInterTy>),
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
    theta: HashMap<(usize, VarId), Vec<(Vec<Option<usize>>, Term)>>,
}

struct TypeIter<'a> {
    ty: &'a RefineInterTy,
}

impl<'a> TypeIter<'a> {
    fn new(ty: &'a RefineInterTy) -> Self {
        Self { ty }
    }

    fn next(&mut self) -> Option<&BTreeSet<RefineInterTy>> {
        match self.ty {
            RefineInterTy::Base(_) => None,
            RefineInterTy::Func(at, rt) => {
                let _ = replace(&mut self.ty, rt);
                Some(at)
            }
        }
    }

    fn next_nth(&mut self, n: usize) {
        for _ in 0..n {
            self.next().unwrap();
        }
    }

    fn rest(&self) -> &RefineInterTy {
        self.ty
    }
}

fn expand(env: &TyEnv<RefineInterTy>) -> TyEnv<RefineInterTy> {}

fn expsub(
    env: &TyEnv<RefineInterTy>,
    term: &HORSTerm,
    theta: &RefineInterTy,
) -> HashSet<(TyEnv<RefineInterTy>, RefineInterTy, TyEnv<RefineInterTy>)> {
    match term {
        Var(id) => {
            let s = env.get(id).unwrap();
            HashSet::from_iter(s.iter().map(|ty| (env.clone(), ty.clone(), env.clone())))
        }
        App(id, args) => {
            let s = env.get(id).unwrap();
            let mut res = HashSet::default();
            for ty in s {
                // tyについて、探索が必要かチェック TODO
                let mut iter = TypeIter::new(ty);
                let result: Vec<_> = args
                    .into_iter()
                    .map(|arg| {
                        // intersection of arg type
                        let result: Vec<_> = iter
                            .next()
                            .unwrap()
                            .into_iter()
                            .map(|interty| expsub(env, arg, interty))
                            .collect();
                        cartesian_product_intersection(result)
                    })
                    .collect();
                let newtheta = iter.rest().clone();
                let mut result = cartesian_product_apply(result, newtheta.clone());
                if id >> 16 > 0 {
                    // resのすべてにxを追加
                    result = result
                        .into_iter()
                        .map(|(mut a, b, mut c)| {
                            add_env(&mut a, *id, ty.clone());
                            add_env(&mut c, *id, b);
                            (a, newtheta.clone(), c)
                        })
                        .collect();
                }
                res = res.intersection(&result).cloned().collect();
            }

            res
        }
    }
}

fn fusion_intersection(
    result: impl Iterator<Item = (TyEnv<RefineInterTy>, RefineInterTy, TyEnv<RefineInterTy>)>,
) -> (
    TyEnv<RefineInterTy>,
    BTreeSet<RefineInterTy>,
    TyEnv<RefineInterTy>,
) {
    let mut res1: TyEnv<RefineInterTy> = BTreeMap::new();
    let mut res2: TyEnv<RefineInterTy> = BTreeMap::new();
    let mut ty = BTreeSet::new();

    for (a, b, c) in result {
        merge_env(&mut res1, a);
        merge_env(&mut res2, c);
        ty.insert(b);
    }

    (res1, ty, res2)
}

fn cartesian_product_intersection(
    cands: Vec<HashSet<(TyEnv<RefineInterTy>, RefineInterTy, TyEnv<RefineInterTy>)>>,
) -> HashSet<(
    TyEnv<RefineInterTy>,
    BTreeSet<RefineInterTy>,
    TyEnv<RefineInterTy>,
)> {
    let mut res = HashSet::default();
    for combo in cands.iter().multi_cartesian_product() {
        res.insert(fusion_intersection(combo.into_iter().cloned()));
    }

    res
}

fn fusion_apply(
    result: impl Iterator<
        Item = (
            TyEnv<RefineInterTy>,
            BTreeSet<RefineInterTy>,
            TyEnv<RefineInterTy>,
        ),
    >,
    base: RefineInterTy,
) -> (TyEnv<RefineInterTy>, RefineInterTy, TyEnv<RefineInterTy>) {
    let mut res1: TyEnv<RefineInterTy> = BTreeMap::new();
    let mut res2: TyEnv<RefineInterTy> = BTreeMap::new();
    let mut ty = base;

    for (a, b, c) in result {
        merge_env(&mut res1, a);
        merge_env(&mut res2, c);
        ty = RefineInterTy::Func(b, Box::new(ty));
    }

    (res1, ty, res2)
}

fn cartesian_product_apply(
    cands: Vec<
        HashSet<(
            TyEnv<RefineInterTy>,
            BTreeSet<RefineInterTy>,
            TyEnv<RefineInterTy>,
        )>,
    >,
    base: RefineInterTy,
) -> HashSet<(TyEnv<RefineInterTy>, RefineInterTy, TyEnv<RefineInterTy>)> {
    let mut res = HashSet::default();
    for combo in cands.iter().multi_cartesian_product() {
        res.insert(fusion_apply(combo.into_iter().cloned(), base.clone()));
    }

    res
}

fn merge_env<T>(env1: &mut TyEnv<T>, env2: TyEnv<T>)
where
    T: Clone + PartialEq + Eq + PartialOrd + Ord,
{
    for (k, v) in env2 {
        if let Some(c) = env1.get_mut(&k) {
            *c = c.intersection(&v).cloned().collect();
        } else {
            env1.insert(k, v);
        }
    }
}

fn shrink(env: &TyEnv<RefineInterTy>) -> TyEnv<RefineInterTy> {}

fn main() {
    println!("Hello, world!");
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
        //             App(Box::new(Arg(0)), vec![App(Box::new(Arg(0)), vec![Arg(1)])]),
        //         ),
        //     ],
        // };

        let scheme = HORS {
            sigma: vec![1, 0],
            toplevel: vec![
                (0, App(Box::new(Var(0x10001)), vec![Var(1), Var(2)])),
                (
                    2,
                    App(
                        Box::new(Var(0)),
                        vec![
                            App(Box::new(Var(0x20000)), vec![Var(0x20001)]),
                            App(
                                Box::new(Var(0x10001)),
                                vec![
                                    Var(0x20000),
                                    App(Box::new(Var(0x20000)), vec![Var(0x20001)]),
                                ],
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
}
