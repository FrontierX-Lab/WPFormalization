import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxTilt
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxMoment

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

theorem density_outside (Q : ClosedField C M) (p : AngleField C M) (k : Fin N) (x : E)
    (h : U.weight k x = 0 ∨ x ∉ M (U.chart k)) : density D Q p k x = 0 := by
  unfold density
  by_cases hw : U.weight k x = 0
  · rw [hw, zero_mul]
  have hx := U.inside k (subset_tsupport _ hw)
  rw [(D.off _ _ hx (h.resolve_left hw)).fderiv_eq, fderiv_zero, Pi.zero_apply, flux_zero,
    mul_zero]

def shellValue (Q : ClosedField C M) (p : AngleField C M) (m : TestField C M)
    (a : ℝ) (k : Fin N) (x : E) :=
  let i := U.chart k
  U.weight k x * flux (Q.val i x - m.val i x • p.bend i x)
    (a • p.bend i x) (a • p.angle i x) (fderiv ℝ (D.test.val i) x)

def sweep (Q : ClosedField C M) (p : AngleField C M) (m : TestField C M)
    (a : ℝ) := density D Q (mul D (offset m a) p)

theorem sweep_sub (Q : ClosedField C M) (p : AngleField C M) (m : TestField C M) (a : ℝ) :
    Vanishing (fun k x => sweep D Q p m a k x - sweep D Q p m 0 k x -
      shellValue D Q p m a k x) := by
  let p₀ := mul D (offset m 0) p
  let q := mul D (constField C M a) p
  have h (k : Fin N) (x : E) :
      density D Q (p₀.add q) k x = sweep D Q p m a k x := by
    unfold sweep
    by_cases hm : x ∈ M (U.chart k)
    · obtain ⟨ha, hb⟩ := offset_add D p m a hm
      rw [density, density, ha, hb]
    rw [density_outside _ _ _ _ _ (.inr hm), density_outside _ _ _ _ _ (.inr hm)]
  have h' (k : Fin N) (x : E) :
      density D (Q.shifted p₀) q k x = shellValue D Q p m a k x := by
    by_cases hw : U.weight k x = 0
    · simp only [density, shellValue, hw, zero_mul]
    by_cases hm : x ∈ M (U.chart k)
    · unfold density shellValue p₀ q
      rw [shifted_level _ _ _ _ _ hm, const_bend]
      have ht := self_flux (Q.val (U.chart k) x) (p.bend (U.chart k) x)
        (p.angle (U.chart k) x) (fderiv ℝ (m.val (U.chart k)) x)
        (fderiv ℝ (D.test.val (U.chart k)) x) (m.val (U.chart k) x) a
      rw [boundaryFlux] at ht
      have ha (R B : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (r : ℝ) :
          levelForm R B θ ζ r a - levelForm R B θ ζ r 0 = a • B := by
        unfold levelForm
        rw [zero_sub, neg_smul, sub_smul]
        abel
      rw [ha] at ht
      simp only [mul, constField, flux_angle_smul, ht]
    have hx := U.inside k (subset_tsupport _ hw)
    rw [density_outside _ _ _ _ _ (.inr hm)]
    simp only [shellValue, (D.off _ _ hx hm).fderiv_eq, fderiv_zero, Pi.zero_apply, flux_zero,
      mul_zero]
  have hf := density_add D Q p₀ q
  simp only [h, h'] at hf
  exact hf

end RingFlux

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
