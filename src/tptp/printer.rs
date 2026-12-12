//! Prints formulas in TPTP syntax, fully parenthesized.

use crate::hol::{DEFINITIONS, EXTENSIONALITY, TEMPLATES};

use super::{EQUALITY_AXIOMS, PForm, PTerm, Role, Statement, free_vars};

fn show_pterm(t: &PTerm, out: &mut String) {
    match t {
        PTerm::Var(v) => out.push_str(v),
        PTerm::App(f, args) => {
            out.push_str(f);
            if !args.is_empty() {
                out.push('(');
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    show_pterm(a, out);
                }
                out.push(')');
            }
        }
        PTerm::Eps(x, body) => {
            out.push_str("(@+[");
            out.push_str(x);
            out.push_str("] : ");
            show_pform(body, out);
            out.push(')');
        }
    }
}

fn show_pform(f: &PForm, out: &mut String) {
    match f {
        PForm::True => out.push_str("$true"),
        PForm::False => out.push_str("$false"),
        PForm::Atom(p, args) => show_pterm(&PTerm::App(p.clone(), args.clone()), out),
        PForm::Eq(a, b) => {
            out.push('(');
            show_pterm(a, out);
            out.push_str(" = ");
            show_pterm(b, out);
            out.push(')');
        }
        PForm::Not(a) => {
            out.push_str("(~ ");
            show_pform(a, out);
            out.push(')');
        }
        PForm::And(xs) | PForm::Or(xs) => {
            let (op, unit) = if matches!(f, PForm::And(_)) { (" & ", "$true") } else { (" | ", "$false") };
            if xs.is_empty() {
                out.push_str(unit);
                return;
            }
            out.push('(');
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push_str(op);
                }
                show_pform(x, out);
            }
            out.push(')');
        }
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            out.push('(');
            show_pform(a, out);
            out.push_str(if matches!(f, PForm::Imp(..)) { " => " } else { " <=> " });
            show_pform(b, out);
            out.push(')');
        }
        PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
            out.push_str(if matches!(f, PForm::Forall(..)) { "(! [" } else { "(? [" });
            out.push_str(&vs.join(","));
            out.push_str("] : ");
            show_pform(b, out);
            out.push(')');
        }
    }
}

/// A literal of a clause as `cnf` writes it, if it is one.
fn show_literal(f: &PForm, out: &mut String) -> bool {
    match f {
        PForm::True | PForm::False | PForm::Atom(..) | PForm::Eq(..) => show_pform(f, out),
        PForm::Not(a) => match &**a {
            PForm::Atom(..) => {
                out.push_str("~ ");
                show_pform(a, out);
            }
            PForm::Eq(x, y) => {
                show_pterm(x, out);
                out.push_str(" != ");
                show_pterm(y, out);
            }
            _ => return false,
        },
        _ => return false,
    }
    true
}

fn literals<'f>(f: &'f PForm, out: &mut Vec<&'f PForm>) {
    match f {
        PForm::Or(xs) => xs.iter().for_each(|x| literals(x, out)),
        _ => out.push(f),
    }
}

/// The statement as it stands in its file, as a leaf of a TSTP derivation:
/// its language (`fof` or `cnf`), its formula and its `file()` source.
pub fn leaf(s: &Statement) -> (&'static str, String, String) {
    let form = s.written_form();
    let mut lits = Vec::new();
    literals(form, &mut lits);
    let mut clause = String::new();
    let is_clause = s.cnf
        && lits.iter().enumerate().all(|(i, l)| {
            if i > 0 {
                clause.push_str(" | ");
            }
            show_literal(l, &mut clause)
        });
    let body = if is_clause { format!("({})", clause) } else { show_formula(form) };
    if &*s.file == EQUALITY_AXIOMS {
        return ("fof", body, "introduced(theory(equality),[])".into());
    }
    if [DEFINITIONS, EXTENSIONALITY, TEMPLATES].contains(&&*s.file) {
        return ("fof", body, "introduced(definition,[],[])".into());
    }
    let file = s.file.replace('\\', "\\\\").replace('\'', "\\'");
    (if is_clause { "cnf" } else { "fof" }, body, format!("file('{}',{})", file, s.name))
}

/// A formula, fully parenthesized.
pub fn show_formula(f: &PForm) -> String {
    let mut out = String::new();
    show_pform(f, &mut out);
    out
}

/// The statement as a closed, fully parenthesized `fof`.
pub fn show_statement(s: &Statement) -> String {
    let mut fv = Vec::new();
    free_vars(&s.form, &mut Vec::new(), &mut fv);
    let mut body = String::new();
    if fv.is_empty() {
        show_pform(&s.form, &mut body);
    } else {
        show_pform(&PForm::Forall(fv, Box::new(s.form.clone())), &mut body);
    }
    let role = match s.role {
        Role::Axiom => "axiom",
        Role::Conjecture => "conjecture",
        Role::NegatedConjecture => "negated_conjecture",
    };
    format!("fof({},{},{}).", s.name, role, body)
}
