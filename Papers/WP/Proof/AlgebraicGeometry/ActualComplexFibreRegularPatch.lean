import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreInverse

/-! Measurable product patches for a submersion of real relative dimension two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch



variable {d e : ℕ} (h : e = d + 1)

theorem regular_patch {x : RealModel e} {f : RealModel e → RealModel d}
    (hf : ContDiffAt ℝ 1 f x) (hs : Function.Surjective (fderiv ℝ f x))
    {s : Set (RealModel e)} (hsx : s ∈ 𝓝 x) (w : RealModel d → ℝ≥0) (hw : Continuous w) :
    ∃ B : Patch e, (∀ y ∈ B.dom, 0 < (B.deriv y).det ∧ B.dom ∈ 𝓝 y ∧
      B.fn y ∈ s ∧ (fun z => f (B.fn z)) =ᶠ[𝓝 y] projection h) ∧
      ∀ᶠ z in 𝓝 x, B.share z = w (f z) := by
  classical
  obtain ⟨g,hg,hd,he⟩ := extend_regular h hf hs
  obtain ⟨p,rfl,hx,hi⟩ := inverse_regular hg hd
  have ht := p.map_source hx
  have hp : ∀ᶠ y in 𝓝 (p x), p.symm y ∈ s :=
    (p.symm.continuousAt ht).eventually (by rwa [p.left_inv hx])
  obtain ⟨U,hu,ho,hz⟩ := mem_nhds_iff.mp
    ((p.open_target.eventually_mem ht).and (hp.and hi))
  have hu' : U ⊆ p.target := fun _ hy => (hu hy).1
  let V := p.symm '' U
  have hv : IsOpen V := p.symm.isOpen_image_of_subset_source ho hu'
  have hv' : V ⊆ p.source := Set.image_subset_iff.mpr fun _ hy => p.map_target (hu' hy)
  let a := U.piecewise (⇑p.symm) 0
  let b := V.piecewise (w ∘ projection h ∘ p) 0
  have hm : Measurable a := (p.symm.continuousOn.mono hu').measurable_piecewise
    continuousOn_const ho.measurableSet
  have hmb : Measurable b :=
    ((hw.comp (projection h).continuous).comp_continuousOn
      (p.continuousOn.mono hv')).measurable_piecewise continuousOn_const hv.measurableSet
  have ha : Set.EqOn a p.symm U := fun _ hy => Set.piecewise_eq_of_mem _ _ _ hy
  have hi' : Set.InjOn a U := (p.symm.injOn.mono hu').congr ha.symm
  have he' (y) (hy : y ∈ U) : a =ᶠ[𝓝 y] p.symm :=
    (ho.eventually_mem hy).mono fun _ h' => ha h'
  have hs' : Function.support b ⊆ a '' U := by
    rw [ha.image_eq]
    intro z hz'
    by_contra hh
    exact hz' (Set.piecewise_eq_of_notMem _ _ _ hh)
  have hf' : ∀ y ∈ U, HasFDerivWithinAt a (fderiv ℝ p.symm y) U y := by
    intro y hy
    exact (((hu hy).2.2.1.hasFDerivAt).congr_of_eventuallyEq (he' y hy)).hasFDerivWithinAt
  have hm' : Measurable fun y => |(fderiv ℝ p.symm y).det| :=
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ p.symm)).abs
  refine ⟨⟨U,a,fderiv ℝ p.symm,b,ho.measurableSet,hm,hm',hmb,hf',hi',hs'⟩,?_,?_⟩
  · intro y hy
    refine ⟨(hu hy).2.2.2,ho.mem_nhds hy,?_,?_⟩
    · change a y ∈ s
      rw [ha hy]
      exact (hu hy).2.1
    filter_upwards [ho.eventually_mem hy] with z hz'
    rw [ha hz',← he,p.right_inv (hu' hz')]
  have hx' : x ∈ V := ⟨p x,hz,p.left_inv hx⟩
  filter_upwards [hv.eventually_mem hx'] with z hz'
  simp [b,hz',he]
end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
