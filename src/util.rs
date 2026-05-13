use std::{collections::HashMap, fmt};

use crate::{Term, VarId};

pub fn const_alpha(mut n: usize) -> String {
    let mut s = String::new();
    loop {
        s.insert(0, (b'a' + (n % 26) as u8) as char);
        n /= 26;
        if n == 0 {
            break;
        }
        n -= 1;
    }
    s
}

pub struct PrettyPrinter {
    var_names: HashMap<VarId, String>,
    next_var: usize,
}

impl PrettyPrinter {
    pub fn new() -> Self {
        Self {
            var_names: HashMap::new(),
            next_var: 0,
        }
    }

    fn assign_var(&mut self, id: VarId) -> String {
        let name = format!("x_{}", self.next_var);
        self.next_var += 1;
        self.var_names.insert(id, name.clone());
        name
    }

    // prec の意味
    //   0: トップレベル（括弧不要）
    //   1: App の左側（Lambda は括弧で囲む）
    //   2: App の右側（App も Lambda も括弧で囲む）
    pub fn fmt_term(&mut self, term: &Term, prec: u8) -> String {
        match term {
            Term::Const(id) => const_alpha(*id),
            Term::Var(id) => {
                if let Some(name) = self.var_names.get(id) {
                    name.clone()
                } else {
                    const_alpha(*id)
                }
            }
            Term::Lambda(x, body) => {
                let var_name = self.assign_var(*x);
                let body_str = self.fmt_term(body, 0);
                let s = format!("λ{}. {}", var_name, body_str);
                if prec >= 1 { format!("({})", s) } else { s }
            }
            Term::App(f, a) => {
                let f_str = self.fmt_term(f, 1);
                let a_str = self.fmt_term(a, 2);
                let s = format!("{} {}", f_str, a_str);
                if prec >= 2 { format!("({})", s) } else { s }
            }
        }
    }
}

impl Default for PrettyPrinter {
    fn default() -> Self {
        Self::new()
    }
}

impl Term {
    pub fn pretty(&self) -> String {
        let mut pp = PrettyPrinter::new();
        pp.fmt_term(self, 0)
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.pretty())
    }
}
