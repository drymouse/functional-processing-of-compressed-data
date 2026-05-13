use std::collections::{BTreeMap, BTreeSet, HashMap};

use proc_as_cd::{HORS, HORSTerm::*, RIT, Term, Transducer, TyEnv};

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
    match &res {
        Ok(t) => println!("boss: {}", t.pretty()),
        Err(_) => println!("boss: {res:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proc_as_cd::Automaton;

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

        let _scheme = HORS {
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

        let _automaton = Automaton {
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
        match &res {
            Ok(t) => println!("boss: {}", t.pretty()),
            Err(_) => println!("boss: {res:?}"),
        }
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
        match &res {
            Ok(t) => println!("simplest: {}", t.pretty()),
            Err(_) => println!("simplest: {res:?}"),
        }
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
        match &res {
            Ok(t) => println!("simple: {}", t.pretty()),
            Err(_) => println!("simple: {res:?}"),
        }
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
        match &res {
            Ok(t) => println!("mid: {}", t.pretty()),
            Err(_) => println!("mid: {res:?}"),
        }
    }

    #[test]
    fn test_hard() {
        let sigma = vec![1, 2, 0]; // a, b, c

        let scheme = HORS {
            sigma: sigma.clone(),
            toplevel: vec![
                (0, App(0x10001, vec![Var(0x10002)])),
                (1, App(0x30000, vec![Var(0x30000), Var(0), Var(2)])),
                (2, App(0x40000, vec![App(0x40000, vec![Var(0x40001)])])),
            ],
        };

        let transducer = Transducer {
            sigma: sigma.clone(),
            state_num: 1,
            theta: HashMap::from([
                (
                    (0, 0),
                    (
                        vec![vec![Some(0)]],
                        Term::Lambda(
                            3,
                            Box::new(Term::App(
                                Box::new(Term::App(
                                    Box::new(Term::Const(1)),
                                    Box::new(Term::Var(3)),
                                )),
                                Box::new(Term::Var(3)),
                            )),
                        ),
                    ),
                ), // q0, a
                ((0, 2), (vec![vec![]], Term::Const(2))),
            ]),
        };

        let ty1 = RIT::Func(BTreeSet::from([RIT::Base(0)]), Box::new(RIT::Base(0)));
        let ty2 = RIT::Func(BTreeSet::from([ty1.clone()]), Box::new(ty1.clone()));
        let ty3 = RIT::Func(BTreeSet::from([ty2.clone()]), Box::new(ty2.clone()));

        let tyenv: TyEnv<RIT> = BTreeMap::from([
            (
                0,
                BTreeSet::from([RIT::Func(
                    BTreeSet::from([RIT::Base(0)]),
                    Box::new(RIT::Base(0)),
                )]),
            ), // a
            (1, BTreeSet::from([])),                   // b
            (2, BTreeSet::from([RIT::Base(0)])),       // e
            (0x10000, BTreeSet::from([RIT::Base(0)])), // S
            (
                0x10001,
                BTreeSet::from([RIT::Func(
                    BTreeSet::from([ty2.clone(), ty3.clone()]),
                    Box::new(RIT::Base(0)),
                )]),
            ),
            (0x10002, BTreeSet::from([ty2.clone(), ty3.clone()])),
        ]);

        let res = transducer.transduce_with_type(scheme, tyenv);
        match &res {
            Ok(t) => println!("hard: {}", t.pretty()),
            Err(_) => println!("hard: {res:?}"),
        }
    }
}
