import Mathlib

/-! Pure original numerical definitions; verbatim bodies from V5NumericalStatements. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Set Filter MeasureTheory Real
open scoped Topology

def factorialIndex (g n : ℕ) : ℕ := 2 * g + n - 3

def tailOrder (R m : ℕ) : ℕ := R + m + 1

def tailCutoff (g n : ℕ) : ℕ := factorialIndex g n / (64 * (n + 1))

def CriticalTailDomain (g n R m : ℕ) : Prop :=
  128 * tailOrder R m * (n + 1) ≤ g ∧
  g ≤ factorialIndex g n ∧ factorialIndex g n ≤ 3 * g ∧
  g ≤ factorialIndex g n - max m (R + 1) + 1 ∧
  tailOrder R m ≤ tailCutoff g n ∧
  (factorialIndex g n : ℝ) / (128 * (n + 1 : ℝ)) ≤ (tailCutoff g n : ℝ) ∧
  tailCutoff g n ≤ factorialIndex g n / 2

def cuspScale (g n : ℕ) : ℝ := (n : ℝ) / sqrt g

def edgeTransition (c : ℝ) : ℝ := c⁻¹

def edgeRadius (g : ℕ) (c : ℝ) : ℝ := (2 + sqrt (c * log g)) / c

def edgeGoodRadius (g : ℕ) (c : ℝ) : ℝ := edgeRadius g c + edgeTransition c + 1

def factorialConvolution (w K : ℕ) : ℝ :=
  ∑ z : Fin w → Fin (K + 1),
    if (∑ i : Fin w, (z i).val) = K then
      ∏ i : Fin w, ((z i).val.factorial : ℝ) else 0

def factorialOutsideMaximum (w K q : ℕ) : ℝ :=
  ∑ z : Fin w → Fin (K + 1),
    if (∑ i : Fin w, (z i).val) = K ∧
        q ≤ K - (Finset.univ.sup fun i => (z i).val) then
      ∏ i : Fin w, ((z i).val.factorial : ℝ) else 0

end WP.V5.Task2.CriticalMoving
