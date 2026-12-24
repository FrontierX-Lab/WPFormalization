import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxRank
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxSweep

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

theorem rank_sweep (Q : ClosedField C M) (p q : AngleField C M)
    (m : TestField C M) (t : ℝ)
    (h : ∀ i, ∀ x ∈ M i, ∃ᶠ y in 𝓝 x, RankVariation D Q p q m i y) :
    Vanishing (fun k x => sweep D Q (p.add q) m t k x - sweep D Q p m t k x) := by
  let u := offset m t
  have h' : ∀ i, ∀ x ∈ M i, flux ((Q.shifted (mul D u p)).val i x)
      ((mul D u q).bend i x) ((mul D u q).angle i x) (fderiv ℝ (D.test.val i) x) = 0 := by
    intro i x hx
    let R := Q.shifted (mul D u p)
    let B := R.shifted (mul D u q)
    have hc := boundary_continuous (R.regular i x hx) (B.regular i x hx)
      ((mul D u q).pair i x hx) ((D.test.regular i x hx).continuousAt_fderiv one_ne_zero)
    simp only [B, ClosedField.shifted, Pi.add_apply, boundaryFlux, add_sub_cancel_left] at hc
    refine frequent_eq hc continuousAt_const ?_
    exact ((h i x hx).and_eventually ((D.open_set i).eventually_mem hx)).mono
      fun y hy => rank_flux D Q p q m t hy.2 hy.1
  have he (k : Fin N) (x : E) :
      sweep D Q (p.add q) m t k x =
      density D Q ((mul D u p).add (mul D u q)) k x := by
    obtain ⟨h₁, h₂⟩ := scale_add D (offset m t) p q (U.chart k) x
    simp only [sweep, density, h₁, h₂, u]
  simp only [he]
  exact density_change D Q _ _ h'

theorem rank_shell (Q : ClosedField C M) (p q : AngleField C M)
    (m : TestField C M) (a : ℝ)
    (h : ∀ i, ∀ x ∈ M i, ∃ᶠ y in 𝓝 x, RankVariation D Q p q m i y) :
    Vanishing (fun k x => shellValue D Q (p.add q) m a k x - shellValue D Q p m a k x) := by
  have h₁ := (rank_sweep D Q p q m a h).sub (rank_sweep D Q p q m 0 h)
  have h₂ := (sweep_sub D Q (p.add q) m a).sub (sweep_sub D Q p m a)
  convert! h₁.sub h₂ using 1
  funext k x
  ring

end RingFlux

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
