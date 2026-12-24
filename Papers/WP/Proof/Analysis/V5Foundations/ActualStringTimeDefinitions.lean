import Papers.WP.Proof.Statements.StringFlow
/-! Byte-extracted original explicit KW time definitions. -/
noncomputable section
namespace WP.V5.Task2.Foundations
/-- The source's initial KW times in the paper's normalization. -/
def initialKWTime (x : ℝ) (k : ℕ) : ℝ :=
  if k=0 then x else if k=1 then 0 else -(iteratedDeriv k X 0).re

/-- The explicit source times after the string flow. -/
def flowedKWTime (x Y : ℝ) (k : ℕ) : ℝ :=
  if k=0 then x-XR Y else if k=1 then 1-a Y else -(iteratedDeriv k X Y).re


end WP.V5.Task2.Foundations
