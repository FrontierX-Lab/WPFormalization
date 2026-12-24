import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationCoherence
import Papers.WP.Proof.Topology.Classical.PlanarInvarianceOfDomain

/-! Density of regular points of a local planar embedding. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami

variable {f : ℂ → ℂ} {x y a : ℂ} {r : ℝ}

open WP.Topology.Classical.PlanarInvarianceOfDomain

theorem planar_image {U : Set ℂ} (hU : IsOpen U) (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  let E := Complex.equivRealProdCLM.toHomeomorph
  let V := E.symm ⁻¹' U
  let g : V → ℝ × ℝ := fun z => E (f (E.symm z.val))
  have hg : Continuous g := E.continuous.comp (hf.comp_continuous
    (E.symm.continuous.comp continuous_subtype_val) (fun x => x.property))
  have hj : Injective g := by
    intro z w h
    exact Subtype.ext (E.symm.injective (hi z.property w.property (E.injective h)))
  have he : f '' U = E ⁻¹' range g := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨E w, by simpa [V] using hw⟩, by simp [g]⟩
    rintro ⟨t, ht⟩
    exact ⟨E.symm t.val, t.property, E.injective ht⟩
  rw [he]
  exact (planar_invariance_of_domain V (hU.preimage E.symm.continuous) g hg hj).preimage
    E.continuous

theorem planar_regular {U : Set ℂ} (hU : IsOpen U) (hh : U.Nonempty)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z) (hi : InjOn f U) :
    ∃ z ∈ U, (fderiv ℝ f z).det ≠ 0 := by
  by_contra! h
  have hz := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun z hz => (hf z hz).hasFDerivAt.hasFDerivWithinAt) h
  have ho := planar_image hU (fun z hz => (hf z hz).continuousAt.continuousWithinAt) hi
  exact (ho.measure_pos volume (hh.image f)).ne' hz

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
