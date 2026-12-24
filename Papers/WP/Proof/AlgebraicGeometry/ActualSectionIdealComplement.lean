import Papers.WP.Proof.Geometry.ActualSingleKernelComparisonFrames
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Outside the actual closed section, its defining ideal is canonically
the whole structure sheaf, including after arbitrary pullback there. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B X : Scheme.{0}} (σ : B ⟶ X) [IsClosedImmersion σ]

/-- The true open complement of the original closed section. -/
def actualSectionComplement : X.Opens :=
  ⟨(Set.range σ)ᶜ, σ.isClosedEmbedding.isClosed_range.isOpen_compl⟩

private theorem sectionComplement_ideal_top :
    σ.ker.comap (actualSectionComplement σ).ι = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
  apply SetLike.coe_injective
  simp only [Closeds.coe_preimage, Scheme.Hom.support_ker,
    σ.isClosedEmbedding.isClosed_range.closure_eq, Closeds.coe_bot]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact x.property hx

set_option maxHeartbeats 900000 in
-- The affine-basis argument keeps the actual restricted scheme-module morphism in view.
/-- The canonical map from the ideal to the unit is an isomorphism on
the actual open away from the given section. -/
theorem actualSectionIdeal_restrictInclusion_complement_isIso :
    IsIso (chartInclusion σ (actualSectionComplement σ).ι) := by
  let j := (actualSectionComplement σ).ι
  let a := chartInclusion σ j
  have hi : IsIso
      ((SheafOfModules.toSheaf (actualSectionComplement σ).toScheme.ringCatSheaf).map a) := by
    have hb : Opens.IsBasis (Set.range
        (fun W : (actualSectionComplement σ).toScheme.affineOpens => W.1)) := by
      convert (actualSectionComplement σ).toScheme.isBasis_affineOpens using 1
      ext W
      simp
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro W
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective ((chartInclusion σ j).app W.1)
    refine ⟨chartInclusion_injective σ j W.1, ?_⟩
    intro b
    have he := chartInclusion_range σ j W
    dsimp only [j] at he
    rw [sectionComplement_ideal_top] at he
    change b ∈ Set.range ((chartInclusion σ (actualSectionComplement σ).ι).app W.1)
    rw [he]
    simp
  have hP : IsIso ((Scheme.Modules.toPresheaf (actualSectionComplement σ).toScheme).map a) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map
      ((SheafOfModules.toSheaf _).map a))
    infer_instance
  exact isIso_of_reflects_iso _ (Scheme.Modules.toPresheaf (actualSectionComplement σ).toScheme)

/-- Any genuine map with image away from the marked locus pulls the
original inclusion back to an isomorphism. -/
theorem actualSectionIdeal_pullbackInclusion_off_range_isIso {Y : Scheme.{0}} (f : Y ⟶ X)
    (hf : Disjoint (Set.range f) (Set.range σ)) :
    IsIso ((Scheme.Modules.pullback f).map (inclusion σ)) := by
  let j := (actualSectionComplement σ).ι
  have hImage : Set.range f ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    exact fun hm => Set.disjoint_left.mp hf hx hm
  let l := IsOpenImmersion.lift j f hImage
  have hl : l ≫ j = f := IsOpenImmersion.lift_fac _ _ _
  have hChart := actualSectionIdeal_restrictInclusion_complement_isIso σ
  let F := Scheme.Modules.restrictFunctor j
  have hI : IsIso (F.map (inclusion σ) ≫ (Scheme.Modules.restrictUnitIso j).hom) := hChart
  have hRestrict : IsIso (F.map (inclusion σ)) :=
    IsIso.of_isIso_comp_right _ (Scheme.Modules.restrictUnitIso j).hom
  have hJ : IsIso ((Scheme.Modules.pullback j).map (inclusion σ)) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback j) (inclusion σ)).mp hRestrict
  have hL : IsIso ((Scheme.Modules.pullback l).map
      ((Scheme.Modules.pullback j).map (inclusion σ))) := inferInstance
  exact (NatIso.isIso_map_iff
    (Scheme.Modules.pullbackComp l j ≪≫ Scheme.Modules.pullbackCongr hl) (inclusion σ)).mp hL

end WP.AlgebraicGeometry.MarkedCurves
