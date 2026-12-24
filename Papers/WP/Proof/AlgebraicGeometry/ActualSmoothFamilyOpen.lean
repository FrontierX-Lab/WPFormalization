import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageSmoothRelativeDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFamilyOpenConditions
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothFromFibre
import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverLocalProperties

/-! The open subfunctor of a proper flat family on which every fibre is smooth of
a fixed relative dimension, tested by arbitrary changes of base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X S T : Scheme.{0}} (p : X ⟶ S) [Flat p] [LocallyOfFinitePresentation p]
    (b : T ⟶ S) (d : ℕ)

private theorem smoothPoint_of_smoothPullback
    (hp : Smooth (pullback.snd p b)) (x : X) (t : T) (ht : p x = b t) :
    x ∈ p.smoothLocus := by
  let j := pullback.snd p b
  have h : Smooth (j.fiberToSpecResidueField t) :=
    MorphismProperty.pullback_snd j (T.fromSpecResidueField t) hp
  have hs : Smooth (p.fiberToSpecResidueField (b t)) :=
    smooth_of_actual_fieldPullback (b.residueFieldMap t).hom
      (isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback p b) t) h
  exact stalk_formallySmooth_of_smooth_residue_fibre p x (ht.symm ▸ hs)

set_option maxHeartbeats 900000 in
-- Compare the original smooth chart with its nonempty pullback over the chosen point.
/-- Over the image of any base change with smooth relative dimension d, every point
lies in the original open of smooth relative dimension d. -/
theorem actualSmoothDimensionAt_of_smoothPullback
    (hp : SmoothOfRelativeDimension d (pullback.snd p b)) (x : X) (t : T) (ht : p x = b t) :
    x ∈ actualSmoothRelativeDimensionOpen p d := by
  let W := p.smoothLocus
  have hx : x ∈ W := smoothPoint_of_smoothPullback p b
    (SmoothOfRelativeDimension.smooth d _) x t ht
  let : Smooth (W.ι ≫ p) := smoothLocus_openRestriction_smooth p
  obtain ⟨V, m, hv, hm⟩ :=
    actualSmooth_exists_fixedRelativeDimensionNeighbourhood (W.ι ≫ p) ⟨x, hx⟩
  let a := V.ι ≫ W.ι
  let z : V.toScheme := ⟨⟨x, hx⟩, hv⟩
  have hz : a z = x := rfl
  have hs : SmoothOfRelativeDimension m (a ≫ p) := by
    rw [show a = V.ι ≫ W.ι from rfl, Category.assoc]
    exact hm
  obtain ⟨y, hy, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := b) x t ht
  let c := pullback.fst p b
  let l := pullback.snd a c
  have hCart := (IsPullback.of_hasPullback a c).paste_vert (IsPullback.of_hasPullback p b)
  have hu : SmoothOfRelativeDimension m (l ≫ pullback.snd p b) :=
    MorphismProperty.of_isPullback hCart hs
  have hd : SmoothOfRelativeDimension d (l ≫ pullback.snd p b) :=
    HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension d) l _ hp
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := c)
    z y (hz.trans hy.symm)
  have hmd := smoothRelativeDimension_eq_of_nonempty (l ≫ pullback.snd p b) w m d hu hd
  have hn : SmoothOfRelativeDimension d (a.opensRange.ι ≫ p) := by
    rw [← a.isoOpensRange_inv_comp, Category.assoc, ← hmd]
    exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension m)
      _ _ hs
  apply TopologicalSpace.Opens.mem_iSup.mpr
  exact ⟨⟨a.opensRange, hn⟩, z, hz⟩

variable [IsProper p]

/-- The open of the base over which the whole original fibre lies in the fixed
smooth relative dimension locus. -/
def actualSmoothFamilyOpen : S.Opens :=
  actualProperFibreContainedOpen p (actualSmoothRelativeDimensionOpen p d)

/-- The open represents smoothness of the original family in every scheme test,
including changes of base with nilpotents. -/
theorem actualSmoothFamilyOpen_iff :
    Set.range b ⊆ Set.range (actualSmoothFamilyOpen p d).ι ↔
      SmoothOfRelativeDimension d (pullback.snd p b) := by
  rw [Scheme.Opens.range_ι]
  constructor
  · intro h
    have hp : (pullback.snd b p) ⁻¹ᵁ actualSmoothRelativeDimensionOpen p d = ⊤ := by
      rw [eq_top_iff]
      intro z _
      let t := pullback.fst b p z
      have ht := (mem_actualProperFibreContainedOpen p (actualSmoothRelativeDimensionOpen p d)
        (b t)).mp (h (Set.mem_range_self t))
      exact ht _ (congrArg (fun f : pullback b p ⟶ S => f z) pullback.condition.symm)
    rw [← pullbackSymmetry_hom_comp_fst p b]
    exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension d) _ _
      (actualSmoothRelativeDimension_of_preimageOpen_eq_top b p d hp)
  · rintro hp _ ⟨t, rfl⟩
    exact (mem_actualProperFibreContainedOpen p _ _).mpr fun x hx =>
      actualSmoothDimensionAt_of_smoothPullback p b d hp x t hx

end WP.AlgebraicGeometry.MarkedCurves
