//! Higher-order problems (THF), translated into first-order logic.

mod elab;
mod encode;
mod sorts;
mod term;

pub use encode::{DEFINITIONS, encode};
pub use sorts::{Sorting, Sorts};
