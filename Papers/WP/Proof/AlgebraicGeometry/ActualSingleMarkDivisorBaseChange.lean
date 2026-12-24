import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorLine
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionIdealComplement
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCanonicalBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierBaseChange

/-! The true ideal and dual line of one marked section commute with
arbitrary Cartesian base change on the entire original total scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.ModuleHomSheaf

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
  (f : T ⟶ S) (k : Fin n)

private abbrev X := F.prestable.curve
private abbrev G := cartesianStableFamily F f
private abbrev Y := (G F f).prestable.curve
private abbrev j := pullback.fst F.prestable.projection f
private abbrev σ := F.prestable.marks k
private abbrev τ := (G F f).prestable.marks k
private abbrev β := stableMarkedIdeal_baseChangeMap F f k

private theorem originalCartierRange_pullback :
    j F f ⁻¹' Set.range (σ F k) = Set.range (τ F f k) := by
  let : IsClosedImmersion (σ F k) := stableMarked_section_isClosedImmersion F k
  let : IsClosedImmersion (τ F f k) := stableMarked_section_isClosedImmersion (G F f) k
  have h := congrArg (fun I : (Y F f).IdealSheafData => (I.support : Set (Y F f)))
    (actualStableMarkedIdeal_baseChange F f k)
  rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Scheme.Hom.support_ker,
    Scheme.Hom.support_ker, (σ F k).isClosedEmbedding.isClosed_range.closure_eq,
    (τ F f k).isClosedEmbedding.isClosed_range.closure_eq] at h
  exact h.symm

private theorem idealComparison_onComplement_isIso :
    letI : IsClosedImmersion (τ F f k) := stableMarked_section_isClosedImmersion (G F f) k
    IsIso ((Scheme.Modules.pullback (actualSectionComplement (τ F f k)).ι).map (β F f k)) := by
  let : IsClosedImmersion (σ F k) := stableMarked_section_isClosedImmersion F k
  let : IsClosedImmersion (τ F f k) := stableMarked_section_isClosedImmersion (G F f) k
  let U := actualSectionComplement (τ F f k)
  let a := U.ι
  have hSource : Disjoint (Set.range (a ≫ j F f)) (Set.range (σ F k)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ hx
    have h : a x ∈ j F f ⁻¹' Set.range (σ F k) := hx
    rw [originalCartierRange_pullback F f k] at h
    exact x.property h
  have hTarget : Disjoint (Set.range a) (Set.range (τ F f k)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ hx
    exact x.property hx
  have hI := actualSectionIdeal_pullbackInclusion_off_range_isIso (σ F k) (a ≫ j F f) hSource
  have hJ := actualSectionIdeal_pullbackInclusion_off_range_isIso (τ F f k) a hTarget
  have hi : IsIso ((Scheme.Modules.pullback a).map
      ((Scheme.Modules.pullback (j F f)).map (inclusion (σ F k)))) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp a (j F f)) _).mpr hI
  have hIso : IsIso ((Scheme.Modules.pullback a).map (β F f k ≫ inclusion (τ F f k))) := by
    rw [show β F f k ≫ inclusion (τ F f k) =
      (Scheme.Modules.pullback (j F f)).map (inclusion (σ F k)) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso (j F f)).hom from beta_inclusion _ _ _ _ _,
      Functor.map_comp]
    infer_instance
  rw [Functor.map_comp] at hIso
  exact IsIso.of_isIso_comp_right _ ((Scheme.Modules.pullback a).map (inclusion (τ F f k)))

set_option maxHeartbeats 1300000 in
-- All local comparisons retain the original two Cartesian schemes.
/-- The ideal of an actual marked section commutes with arbitrary base
change, by the original section charts and the actual complement. -/
theorem stableMarkedIdeal_baseChangeMap_isIso : IsIso (β F f k) := by
  classical
  let : IsClosedImmersion (τ F f k) := stableMarked_section_isClosedImmersion (G F f) k
  have localIso (x : Y F f) : ∃ (Z : Scheme.{0}) (a : Z ⟶ Y F f),
      IsOpenImmersion a ∧ x ∈ Set.range a ∧ IsIso ((Scheme.Modules.pullback a).map (β F f k)) := by
    by_cases hx : x ∈ Set.range (τ F f k)
    · obtain ⟨t,rfl⟩ := hx
      obtain ⟨C⟩ := stableMarkedAffineSectionChart_exists F k (f t)
      have ht : t ∈ f ⁻¹ᵁ C.baseOpen := C.point_mem
      obtain ⟨_, ⟨V,hV,rfl⟩, htV,hsub⟩ :=
        T.isBasis_affineOpens.exists_subset_of_mem_open ht (f ⁻¹ᵁ C.baseOpen).2
      let v := hV.fromSpec
      let r := f.appLE C.baseOpen V hsub
      have hv : v ≫ f = Spec.map r ≫ C.baseAffine.fromSpec :=
        (IsAffineOpen.SpecMap_appLE_fromSpec f C.baseAffine hV hsub).symm
      obtain ⟨Z,a,m,ha,hm,hI⟩ := stableMarkedIdeal_baseChange_chart_exists F k f C v r hv
      obtain ⟨z,hz⟩ : t ∈ Set.range v := hV.range_fromSpec.symm ▸ htV
      refine ⟨Z,a,ha,⟨m z,?_⟩,hI⟩
      have he := congrArg (fun w => w z) hm
      exact he.trans (congrArg (τ F f k) hz)
    · let U := actualSectionComplement (τ F f k)
      refine ⟨U.toScheme,U.ι,inferInstance,?_,idealComparison_onComplement_isIso F f k⟩
      rw [Scheme.Opens.range_ι]
      exact hx
  choose Z a ha hr hIso using localIso
  let 𝒰 : (Y F f).OpenCover := Scheme.Cover.mkOfCovers (Y F f) Z a
    (fun x => by obtain ⟨z,hz⟩ := hr x; exact ⟨x,z,hz⟩) ha
  exact isIso_of_openCover_pullbacks 𝒰 _ hIso

/-- The positive line of an actual marked section commutes with every
Cartesian base change of the original stable family. -/
def actualSingleMarkDivisorLine_baseChangeIso :
    (Scheme.Modules.pullback (j F f)).obj (actualSingleMarkDivisorLine F k) ≅
      actualSingleMarkDivisorLine (G F f) k := by
  let h := actualSingleMarkDivisorLine_homComparison_isIso_over_any_base F k (j F f)
  let b := stableMarkedIdeal_baseChangeMap_isIso F f k
  exact asIso (Pullback.comparison (j F f) (ideal (σ F k)) (unit (X F))) ≪≫
    Pullback.homIso (Y F f) (asIso (β F f k)) (WP.Geometry.GlobalConormal.unitPullbackIso (j F f))

end WP.AlgebraicGeometry.MarkedCurves
