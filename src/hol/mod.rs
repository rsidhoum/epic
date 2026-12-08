//! Higher-order problems (THF), translated into first-order logic.

mod elab;
mod encode;
mod heads;
mod sorts;
mod templates;
mod term;

pub use encode::{DEFINITIONS, EXTENSIONALITY, TEMPLATES, encode};
pub use heads::{Applied, Heads};
pub use sorts::{Head, Lambda, Sorting, Sorts};
pub use term::Ty;
