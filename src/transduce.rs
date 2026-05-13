use std::{
    collections::{BTreeSet, HashMap},
    mem::replace,
};

use crate::{HORS, HORSTerm, RIT, RefineInterTy, Term, Transducer, TyEnv, VarId};
use HORSTerm::*;

pub fn type_match(ty1: &RefineInterTy, ty2: &RefineInterTy) -> bool {
    ty1 == ty2
}

pub fn add_env<T>(env: &mut TyEnv<T>, id: VarId, ty: T)
where
    T: Clone + PartialEq + Eq + PartialOrd + Ord,
{
    if let Some(c) = env.get_mut(&id) {
        c.insert(ty);
    } else {
        env.insert(id, BTreeSet::from([ty]));
    }
}

impl Transducer {
    pub fn transduce_with_type(&self, prog: HORS, env: TyEnv<RefineInterTy>) -> Result<Term, ()> {
        let mut inner = TransduceInner::new(self, prog, env);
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
