//! Higher-order problems (THF), translated into first-order logic.

mod elab;
mod encode;
mod sorts;
mod templates;
mod term;

pub use encode::{DEFINITIONS, TEMPLATES, encode};
pub use sorts::{Sorting, Sorts};
