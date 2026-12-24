import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxField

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

def density (Q : ClosedField C M) (p : AngleField C M) (k : Fin N) (x : E) :=
  U.weight k x * flux (Q.val (U.chart k) x) (p.bend (U.chart k) x)
    (p.angle (U.chart k) x) (fderiv ℝ (D.test.val (U.chart k)) x)

theorem density_add (Q : ClosedField C M) (p q : AngleField C M) :
    Vanishing (fun k x => density D Q (p.add q) k x - density D Q p k x -
      density D (Q.shifted p) q k x) := by
  have h := flux_triangle C U D.exchange M D.transport Q.val p.angle p.bend Q.regular
    p.pair Q.change p.angle_change p.bend_change q.angle q.bend q.pair q.angle_change
    q.bend_change D.test.val D.test.regular D.off D.test.change
  simpa only [Vanishing, density, AngleField.add, ClosedField.shifted, Pi.add_apply, triangle,
    mul_sub] using h

theorem density_change (Q : ClosedField C M) (p q : AngleField C M)
    (h : ∀ i, ∀ x ∈ M i, flux ((Q.shifted p).val i x) (q.bend i x) (q.angle i x)
      (fderiv ℝ (D.test.val i) x) = 0) :
    Vanishing (fun k x => density D Q (p.add q) k x - density D Q p k x) := by
  have hz (k : Fin N) (x : E) : density D (Q.shifted p) q k x = 0 := by
    unfold density
    by_cases hw : U.weight k x = 0
    · rw [hw, zero_mul]
    have hx := U.inside k (subset_tsupport _ hw)
    by_cases hm : x ∈ M (U.chart k)
    · rw [h _ _ hm, mul_zero]
    rw [(D.off _ _ hx hm).fderiv_eq, fderiv_zero, Pi.zero_apply, flux_zero, mul_zero]
  simpa only [hz, sub_zero] using density_add D Q p q

theorem density_tilt (Q : ClosedField C M) (p q : AngleField C M) (u : TestField C M)
    (h : ∀ i, ∀ x ∈ M i, ∃ τ : E, τ ≠ 0 ∧ fderiv ℝ (D.test.val i) x τ = 0 ∧
      q.angle i x ![τ] = 0 ∧ (∀ v, q.bend i x ![τ, v] = 0) ∧
      ∀ v, fderiv ℝ (D.test.val i) x v = 0 → (Q.shifted p).val i x ![τ, v] = 0) :
    Vanishing (fun k x => density D Q (p.add (mul D u q)) k x - density D Q p k x) := by
  apply density_change
  intro i x hx
  obtain ⟨τ, ht, hd, hq, hb, hω⟩ := h i x hx
  refine flux_proportional _ _ _ (q.angle i x) _ τ (fderiv ℝ (u.val i) x τ)
    ht hd ?_ hq hω ?_ (.inr ⟨u.val i x, rfl⟩)
  · rw [mul, ContinuousAlternatingMap.smul_apply, hq, smul_zero]
  intro v hv
  have ha : (0 : Fin 2).removeNth ![τ, v] = ![v] := by funext r; fin_cases r; rfl
  have hz : (1 : Fin 2).removeNth ![τ, v] = ![τ] := by funext r; fin_cases r; rfl
  rw [mul, ContinuousAlternatingMap.add_apply, hω v hv, zero_add,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    hb, smul_zero, add_zero, realModelOneWedge_apply, Fin.sum_univ_two]
  simp [ha, hz, hq]

end RingFlux

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
