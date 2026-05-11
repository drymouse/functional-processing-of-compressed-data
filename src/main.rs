use std::collections::HashMap;

type ConstId = usize;
type VarId = usize;

#[derive(Debug, PartialEq, Eq)]
enum Term {
    Const(ConstId),
    Var(VarId),
    Lambda(VarId, Box<Self>),
    App(Box<Self>, Box<Self>),
}

use Term::*;

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum InterTy {
    Base,
    Func(Vec<InterTy>, Box<InterTy>),
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum RefineInterTy {
    Base(usize),
    Func(Vec<InterTy>, Box<InterTy>),
}

type TyEnv<T> = HashMap<VarId, Vec<T>>;

#[derive(Debug)]
enum DeriveTree<T> {
    LambdaAbs(TyEnv<T>, Term, T, Box<Self>),
    Apply(TyEnv<T>, Term, T, Box<Self>, Vec<Self>),
}

impl<T> DeriveTree<T> {
    fn term(&self) -> &Term {
        match self {
            LambdaAbs(_, term, _, _) => term,
            Apply(_, term, _, _, _) => term,
        }
    }
}

use DeriveTree::*;

#[derive(Debug)]
struct Automaton {
    sigma: HashMap<ConstId, usize>,
    state_num: usize,
    delta: HashMap<(usize, ConstId), Vec<Vec<Option<usize>>>>,
}

#[derive(Debug)]
struct Transducer {
    sigma: HashMap<ConstId, usize>,
    state_num: usize,
    theta: HashMap<(usize, ConstId), Vec<(Vec<Option<usize>>, Term)>>,
}

fn verify_automaton_derive_tree(tree: &DeriveTree<RefineInterTy>, automaton: &Automaton) -> bool {
    match tree {
        LambdaAbs(tyenv, Lambda(x, m), RefineInterTy::Func(aty, rty), prev) => {
            !tyenv.contains_key(x)
                && m.as_ref() == prev.term()
                && verify_automaton_derive_tree(prev, automaton)
        }
        Apply(tyenv, App(func, arg), ty, prev_func, prev_args) => true,
        _ => false,
    }
}

fn main() {
    println!("Hello, world!");
}
