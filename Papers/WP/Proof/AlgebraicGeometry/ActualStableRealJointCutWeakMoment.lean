import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakPolynomial

/-! The normal flux ignores any two-form containing the moment differential. -/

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


def levelForm (Q T : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (m t : ℝ) :=
  Q + (realModelOneWedge (-ζ) θ + (t - m) • T)

theorem level_pull (Q T : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (m : ℝ)
    (L : E →L[ℝ] E) (hL : ∀ v, ζ (L v) = 0) :
    (levelForm Q T θ ζ m m).compContinuousLinearMap L = Q.compContinuousLinearMap L := by
  unfold levelForm
  rw [sub_self, zero_smul, add_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  change (Q + realModelOneWedge (-ζ) θ) (L ∘ v) = Q (L ∘ v)
  simp [realModelOneWedge_apply, hL]

theorem level_boundary (Q T B : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (m : ℝ) :
    boundaryFlux (levelForm Q T θ ζ m m) B θ ζ = boundaryFlux Q B θ ζ := by
  cases d with
  | zero => rfl
  | succ j =>
    let Y := levelForm Q T θ ζ m m
    unfold boundaryFlux
    rw [flux_succ, flux_succ]
    suffices he : realModelOneWedge ζ (transgress Y (B - Y) θ j) =
        realModelOneWedge ζ (transgress Q (B - Q) θ j) by rw [he]
    apply wedge_congr
    intro v hv
    obtain ⟨L, hL, hl⟩ := to_kernel ζ
    have he : L ∘ v = v := funext fun i => hl _ (hv i)
    have e : Y.compContinuousLinearMap L = Q.compContinuousLinearMap L :=
      level_pull Q T θ ζ m L hL
    have hp : (transgress Y (B - Y) θ j).compContinuousLinearMap L =
        (transgress Q (B - Q) θ j).compContinuousLinearMap L := by
      have hsub (R : Alt (j + 1) 2) : (B - R).compContinuousLinearMap L =
          B.compContinuousLinearMap L - R.compContinuousLinearMap L := rfl
      rw [← transgress_pullback, ← transgress_pullback, hsub, hsub, e]
    have hj : transgress Y (B - Y) θ j (L ∘ v) =
        transgress Q (B - Q) θ j (L ∘ v) :=
      congrArg (fun a : Alt (j + 1) (2 * j + 1) => a v) hp
    rwa [he] at hj

theorem level_polynomial (Q T B : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (m w : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
      ∀ t, w * boundaryFlux (levelForm Q T θ ζ m t) B θ ζ = p.eval t := by
  obtain ⟨p, hp, he⟩ := boundary_polynomial (levelForm Q T θ ζ m 0) T B θ ζ
  refine ⟨Polynomial.C w * p, Polynomial.natDegree_mul_le.trans ?_, fun t => ?_⟩
  · rw [Polynomial.natDegree_C, zero_add]
    exact hp
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← he]
  have h : levelForm Q T θ ζ m 0 + t • T = levelForm Q T θ ζ m t := by
    simp only [levelForm, sub_smul, zero_smul]
    abel
  rw [h]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
