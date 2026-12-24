import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatNat

/-! Evaluation in natural numbers with fixed denominators. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

def H : ℕ :=
  47670975751930153109342299493559486122075457785584498101795530 * 10 ^ 60 +
    134528599986965111267028390696622352067624642243689709568000

def uh (h : ℕ) := H * oddFactorial (3 * h - 2) / (24 ^ h * h.factorial)
def wh (h : ℕ) := uh h / (120 * h - 87)
def lh (h : ℕ) := uh h / (120 * h - 147)

def bx (h : ℕ) := if h = 1 then 500 else 1800 * h - 693
def wx (h : ℕ) := 1800 * h - 1305
def lx (h : ℕ) := 1800 * h - 2205

def bn (h i : ℕ) :=
  if i ≤ 3 * h then uh h * (6 * h - 1 - 2 * (3 * h - i)) * tn (bx h) (3 * h - i) else 0

def wn (h i : ℕ) :=
  if i ≤ 3 * h - 2 then
    wh h * (120 * h - 87 - 40 * (3 * h - 2 - i)) * tn (wx h) (3 * h - 2 - i)
  else 0

def lon (g m : ℕ) := lh g * (120 * g - 147 - 40 * m) * tn (lx g) m

private theorem huCheck : ∀ h : Fin 24, 1 ≤ h.val →
    uh h.val * (24 ^ h.val * h.val.factorial) = H * oddFactorial (3 * h.val - 2) := by
  decide +kernel

theorem uh_eq (h : ℕ) (hh : 1 ≤ h) (ht : h ≤ 23) :
    uh h * (24 ^ h * h.factorial) = H * oddFactorial (3 * h - 2) :=
  huCheck ⟨h, by omega⟩ hh

private theorem hwCheck : ∀ h : Fin 23, 2 ≤ h.val →
    wh h.val * (120 * h.val - 87) = uh h.val := by
  decide +kernel

theorem wh_eq (h : ℕ) (hh : 2 ≤ h) (ht : h ≤ 22) : wh h * (120 * h - 87) = uh h :=
  hwCheck ⟨h, by omega⟩ hh

private theorem hlCheck : ∀ h : Fin 24, 11 ≤ h.val →
    lh h.val * (120 * h.val - 147) = uh h.val := by
  decide +kernel

theorem lh_eq (h : ℕ) (hh : 11 ≤ h) (ht : h < 24) : lh h * (120 * h - 147) = uh h :=
  hlCheck ⟨h, ht⟩ hh

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
