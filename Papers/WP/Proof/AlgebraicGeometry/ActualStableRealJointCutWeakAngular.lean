import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakCancel

/-! The flux of an angular primitive sees only its value on the twist direction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem transgress_sub (Q A : Alt d 2) (η θ : Alt d 1) (r : ℝ) (j : ℕ) :
    transgress Q A (η - r • θ) j =
      transgress Q A η j - r • transgress Q A θ j := by
  induction j with
  | zero => simp [transgress]
  | succ j ih =>
    simp only [transgress, ih, _root_.map_sub, map_smul, _root_.sub_apply,
      _root_.smul_apply, smul_add]
    abel

theorem flux_sub (Q A : Alt d 2) (η θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (r : ℝ) :
    flux Q A (η - r • θ) ζ = flux Q A η ζ - r * flux Q A θ ζ := by
  cases d with
  | zero =>
    change (0 : ℝ) = 0 - r * 0
    ring
  | succ j =>
    let R := Alt (j + 1) (2 * j + 1)
    let B := ContinuousLinearMap.smulRightL ℝ (RealModel (j + 1)) R ζ
    let L := alternatizeUncurryFinCLM (n := 2 * j + 1) ℝ (RealModel (j + 1)) ℝ
    let e := Pi.basisFun ℝ (Fin (2 * j + 1 + 1))
    change (L (B (transgress Q A (η - r • θ) j))) e / (j + 1).factorial =
      (L (B (transgress Q A η j))) e / (j + 1).factorial -
        r * ((L (B (transgress Q A θ j))) e / (j + 1).factorial)
    rw [transgress_sub, _root_.map_sub, map_smul, _root_.map_sub, map_smul,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      sub_div, mul_div_assoc]

theorem flux_angular (Q A : Alt d 2) (η θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (τ : E)
    (hθ : θ ![τ] = 1) (hζ : ζ τ = 0)
    (hQ : ∀ v, ζ v = 0 → Q ![τ, v] = 0)
    (hB : ∀ v, ζ v = 0 → (Q + A) ![τ, v] = 0) :
    flux Q A η ζ = η ![τ] * flux Q A θ ζ := by
  have hn : τ ≠ 0 := by
    intro ht
    have h : θ ![τ] = 0 := θ.toAlternatingMap.map_coord_zero 0 ht
    exact zero_ne_one (h.symm.trans hθ)
  rw [← sub_eq_zero, ← flux_sub]
  refine flux_cancel Q A _ ζ τ hn hζ ?_ hQ hB
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, hθ,
    smul_eq_mul, mul_one, sub_self]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
