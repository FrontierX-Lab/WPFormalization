import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafTotal
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchReindex

/-! Transport analytic families of ordinary points along a chart comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped ContDiff Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem paired_points {S T V : Scheme.{0}} [IsAffine S] [IsAffine T] [IsAffine V]
    (f : V ⟶ S) (g : T ⟶ S) [Etale g]
    {p : E} {a : E → Point V} {b : E → Point T}
    (ha : AnalyticPoints a p) (hb : AnalyticPoints b p)
    (hp : ∀ᶠ z in 𝓝 p, a z ≫ f = b z ≫ g) :
    ∃ c : E → Point (pullback f g), AnalyticPoints c p ∧
      ∀ᶠ z in 𝓝 p, c z ≫ pullback.fst f g = a z ∧ c z ≫ pullback.snd f g = b z := by
  let d := Module.finrank ℂ E
  let e : E ≃L[ℂ] Model d := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hu := e.symm.continuous.tendsto (e p)
  rw [e.symm_apply_apply] at hu
  have hv : AnalyticPoints (a ∘ e.symm) (e p) := by
    filter_upwards [hu.eventually ha] with z hz u
    exact (hz u).comp (e.symm.analyticAt _)
  have hw : AnalyticPoints (b ∘ e.symm) (e p) := by
    filter_upwards [hu.eventually hb] with z hz u
    exact (hz u).comp (e.symm.analyticAt _)
  obtain ⟨c,hc,h⟩ := lift_product f g hv hw (hu.eventually hp)
  refine ⟨c ∘ e,?_,?_⟩
  · filter_upwards [(e.continuous.tendsto p).eventually hc] with z hz u
    exact (hz u).comp (e.analyticAt _)
  filter_upwards [(e.continuous.tendsto p).eventually h] with z hz
  simpa only [Function.comp_apply,e.symm_apply_apply] using hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus
