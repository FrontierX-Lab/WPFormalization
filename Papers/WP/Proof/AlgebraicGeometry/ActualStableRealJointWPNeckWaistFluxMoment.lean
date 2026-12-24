import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxField
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularSelf
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularCoefficient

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

def offset (m : TestField C M) (t : ℝ) : TestField C M where
  val i y := t - m.val i y
  regular i y hy := contDiffAt_const.sub (m.regular i y hy)
  change e y hy hm := congrArg (t - ·) (m.change e y hy hm)

def constField (C : OpenSmoothChartArrows I J E) (M : I → Set E) (t : ℝ) : TestField C M where
  val _ _ := t
  regular _ _ _ := contDiffAt_const
  change _ _ _ _ := rfl

theorem offset_deriv (m : TestField C M) (t : ℝ) {i : I} {x : E} (hx : x ∈ M i) :
    fderiv ℝ ((offset m t).val i) x = -fderiv ℝ (m.val i) x :=
  (((m.regular i x hx).differentiableAt one_ne_zero).hasFDerivAt.const_sub t).fderiv

theorem const_bend (p : AngleField C M) (t : ℝ) (i : I) (x : E) :
    (mul D (constField C M t) p).bend i x = t • p.bend i x := by
  simp only [mul, constField, fderiv_const_apply, Surgery.one_zero, zero_add]

theorem shifted_level (Q : ClosedField C M) (p : AngleField C M) (m : TestField C M) (t : ℝ)
    {i : I} {x : E} (hx : x ∈ M i) :
    (Q.shifted (mul D (offset m t) p)).val i x =
      levelForm (Q.val i x) (p.bend i x) (p.angle i x) (fderiv ℝ (m.val i) x)
        (m.val i x) t := by
  simp only [ClosedField.shifted, Pi.add_apply, mul, offset_deriv m t hx]
  rfl

theorem offset_add (p : AngleField C M) (m : TestField C M) (t : ℝ)
    {i : I} {x : E} (hx : x ∈ M i) :
    let p₀ := mul D (offset m 0) p
    let q := mul D (constField C M t) p
    let pₜ := mul D (offset m t) p
    (p₀.add q).angle i x = pₜ.angle i x ∧ (p₀.add q).bend i x = pₜ.bend i x := by
  simp only [AngleField.add, Pi.add_apply, const_bend]
  simp only [mul, offset_deriv m t hx, offset_deriv m 0 hx]
  change (0 - m.val i x) • _ + t • _ = (t - m.val i x) • _ ∧
    _ + (0 - m.val i x) • _ + t • _ = _ + (t - m.val i x) • _
  rw [add_assoc, ← add_smul, ← add_smul, show (0 - m.val i x) + t = t - m.val i x by ring]
  exact ⟨rfl, rfl⟩

theorem scale_add (u : TestField C M) (p q : AngleField C M) (i : I) (x : E) :
    let a := mul D u (p.add q)
    let b := (mul D u p).add (mul D u q)
    a.angle i x = b.angle i x ∧ a.bend i x = b.bend i x := by
  have he (f : E →L[ℝ] ℝ) (η θ : Alt d 1) :
      realModelOneWedge f (η + θ) = realModelOneWedge f η + realModelOneWedge f θ := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.add_apply, realModelOneWedge_apply, smul_add,
      Finset.sum_add_distrib]
  simp only [mul, AngleField.add, Pi.add_apply, smul_add, he]
  exact ⟨trivial, add_add_add_comm _ _ _ _⟩

end RingFlux

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
