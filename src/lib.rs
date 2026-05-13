use std::collections::{BTreeMap, BTreeSet, HashMap};

pub mod transduce;
pub mod util;

pub type VarId = usize;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Const(VarId),
    Var(VarId),
    Lambda(VarId, Box<Self>),
    App(Box<Self>, Box<Self>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HORS {
    pub sigma: Vec<usize>,
    pub toplevel: Vec<(usize, HORSTerm)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum HORSTerm {
    App(VarId, Vec<Self>),
    Var(VarId),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TypedHORSTerm {
    App(VarId, BTreeSet<RefineInterTy>, Vec<Self>),
    Var(VarId, BTreeSet<RefineInterTy>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum InterTy {
    Base,
    Func(BTreeSet<InterTy>, Box<InterTy>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RefineInterTy {
    Base(usize),
    Func(BTreeSet<RefineInterTy>, Box<RefineInterTy>),
}

pub use RefineInterTy as RIT;

pub type TyEnv<T> = BTreeMap<VarId, BTreeSet<T>>;

#[derive(Debug, Clone)]
pub struct Automaton {
    pub sigma: Vec<usize>,
    pub state_num: usize,
    pub delta: HashMap<(usize, VarId), Vec<Vec<Option<usize>>>>,
}

#[derive(Debug, Clone)]
pub struct Transducer {
    pub sigma: Vec<usize>,
    pub state_num: usize,
    pub theta: HashMap<(usize, VarId), (Vec<Vec<Option<usize>>>, Term)>,
}
