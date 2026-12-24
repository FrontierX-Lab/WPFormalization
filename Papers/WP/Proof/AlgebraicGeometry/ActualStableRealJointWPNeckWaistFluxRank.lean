import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxTilt
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakDense
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakFrozen

/-! Stokes comparison for successive changes of primitive on an open set. -/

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


variable {I J : Type} {N : ℕ}


namespace RingFlux

variable {C : OpenSmoothChartArrows I J (RealModel d)} {M : I → Set (RealModel d)}
variable {U : TracePartition C N} (D : TestData C M U)

def RankVariation (Q : ClosedField C M) (p q : AngleField C M)
    (m : TestField C M) (i : I) (x : E) : Prop :=
  q.angle i x = 0 ∨
  ∃ τ : E, τ ≠ 0 ∧ fderiv ℝ (D.test.val i) x τ = 0 ∧
    p.angle i x ![τ] = 1 ∧ (∀ v, p.bend i x ![τ, v] = 0) ∧
    (∀ v, Q.val i x ![τ, v] = -fderiv ℝ (m.val i) x v) ∧
    q.angle i x ![τ] = 0 ∧ ∃ r : ℝ, ∀ v, q.bend i x ![τ, v] = r * q.angle i x ![v]

theorem rank_scalar (Q : ClosedField C M) (p q : AngleField C M)
    (m u : TestField C M) (i : I) (x : E)
    (h : ∃ τ : E, τ ≠ 0 ∧ fderiv ℝ (D.test.val i) x τ = 0 ∧
      p.angle i x ![τ] = 1 ∧ (∀ v, p.bend i x ![τ, v] = 0) ∧
      (∀ v, Q.val i x ![τ, v] = -fderiv ℝ (m.val i) x v) ∧
      q.angle i x ![τ] = 0 ∧ ∀ v, q.bend i x ![τ, v] = 0) :
    RankVariation D Q p (mul D u q) m i x := by
  obtain ⟨τ, ht, hd, hp, hb, hω, hq, hq'⟩ := h
  by_cases hu : u.val i x = 0
  · left
    simp only [mul, hu, zero_smul]
  refine .inr ⟨τ, ht, hd, hp, hb, hω, ?_, fderiv ℝ (u.val i) x τ / u.val i x, ?_⟩
  · rw [mul, ContinuousAlternatingMap.smul_apply, hq, smul_zero]
  intro v
  have ha : (0 : Fin 2).removeNth ![τ, v] = ![v] := by funext r; fin_cases r; rfl
  have hz : (1 : Fin 2).removeNth ![τ, v] = ![τ] := by funext r; fin_cases r; rfl
  rw [mul, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    hq', smul_zero, add_zero, realModelOneWedge_apply, Fin.sum_univ_two,
    ContinuousAlternatingMap.smul_apply]
  simp only [smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ hu]
  simp [ha, hz, hq]

theorem rank_flux (Q : ClosedField C M) (p q : AngleField C M)
    (m : TestField C M) (t : ℝ) {i : I} {x : E} (hx : x ∈ M i)
    (h : RankVariation D Q p q m i x) :
    let u := offset m t
    let R := (Q.shifted (mul D u p)).val i x
    flux R ((mul D u q).bend i x) ((mul D u q).angle i x)
      (fderiv ℝ (D.test.val i) x) = 0 := by
  intro u R
  rcases h with h | ⟨τ, ht, hd, hp, hb, hω, hq, r, hr⟩
  · have hz : (mul D u q).angle i x = 0 := by simp only [mul, h, smul_zero]
    rw [hz]
    simpa only [smul_zero, sub_zero, one_mul, sub_self] using
      flux_sub R ((mul D u q).bend i x) 0 0 (fderiv ℝ (D.test.val i) x) 1
  have hR (v : E) : R ![τ, v] = 0 := by
    rw [show R = _ from shifted_level D Q p m t hx]
    exact level_horizontal _ _ _ _ _ _ hp hω hb v
  refine flux_proportional _ _ _ (q.angle i x) _ τ
    (fderiv ℝ (u.val i) x τ + u.val i x * r) ht hd ?_ hq (fun v _ => hR v) ?_
    (.inr ⟨u.val i x, rfl⟩)
  · rw [mul, ContinuousAlternatingMap.smul_apply, hq, smul_zero]
  intro v _
  have ha : (0 : Fin 2).removeNth ![τ, v] = ![v] := by funext z; fin_cases z; rfl
  have hz : (1 : Fin 2).removeNth ![τ, v] = ![τ] := by funext z; fin_cases z; rfl
  rw [mul, ContinuousAlternatingMap.add_apply, hR v, zero_add,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    hr, realModelOneWedge_apply, Fin.sum_univ_two]
  simp [ha, hz, hq, add_mul, mul_assoc]

end RingFlux

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
