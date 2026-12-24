import Papers.WP.Proof.Geometry.ActualGlobalGeometricFibreAtlas

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.ThreePatchBase WP.Geometry.ProjectiveMarkedSmoothing
namespace WP.Geometry.GlobalStability
open ProjectiveNodeComponents ThreePatchBase GlobalFourMarked Prestable
variable (K : Type) [Field K]

instance global_proper : IsProper (projection K) := GlobalFourMarked.projection_proper K
instance global_flat : Flat (projection K) := GlobalFourMarked.projection_flat K
instance global_lfp : LocallyOfFinitePresentation (projection K) :=
  GlobalFourMarked.projection_lfp K

instance global_connected : GeometricallyConnected (projection K) := by
  let : IsZariskiLocalAtTarget @GeometricallyConnected := by
    rw [GeometricallyConnected.eq_geometrically]
    infer_instance
  have := GeneralFibreGlobal.geometricallyConnected K
  have hp : GeometricallyConnected (ProjectiveMarkedSmoothing.structureMorphism K) := by
    change GeometricallyConnected (pullback.snd _ _)
    infer_instance
  apply IsZariskiLocalAtTarget.of_openCover (P := @GeometricallyConnected)
    (ThreePatchBase.openCover K)
  intro i
  change Fin 3 at i
  change GeometricallyConnected (pullback.snd (projection K) (openPatch K i))
  rw [← (local_isPullback K i).flip.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected)]
  exact hp

instance global_reduced : GeometricallyReduced (projection K) := by
  let : IsZariskiLocalAtTarget @GeometricallyReduced := by
    rw [GeometricallyReduced.eq_geometrically]
    infer_instance
  have := GeneralFibreReduced.geometricallyReduced K
  have hp : GeometricallyReduced (ProjectiveMarkedSmoothing.structureMorphism K) := by
    change GeometricallyReduced (pullback.snd _ _)
    infer_instance
  apply IsZariskiLocalAtTarget.of_openCover (P := @GeometricallyReduced)
    (ThreePatchBase.openCover K)
  intro i
  change Fin 3 at i
  change GeometricallyReduced (pullback.snd (projection K) (openPatch K i))
  rw [← (local_isPullback K i).flip.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyReduced)]
  exact hp

section FieldTransport
variable (L : Type) [Field L] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of L))
    (ρ : Polynomial K →+* L) (e : X ≅ GeneralFieldFibre.Fibre K L ρ)
    (hg : e.hom ≫ GeneralFieldFibre.structureMorphism K L ρ = q)

include e in
theorem nativeH1_subsingleton_of_fieldIso : Subsingleton (nativeStructureCohomology q 1) := by
  let := structureHasExt X
  let F := structureAb X
  let i : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  exact subsingleton_H1_of_global_surjective S hS
    (ProjectiveH1.global_surjective_of_structure_iso e.symm
      (Prestable.field_global_lifts K L ρ) i (cokernel.π i) (cokernel.condition i) hS)

include hg in
theorem fieldDataOfIso : PrestableFieldFibre q 0 := by
  have hproper : IsProper q := by
    have := fieldFibre_proper K L ρ
    rw [← hg]
    infer_instance
  have hdim : topologicalKrullDim X = 1 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
    exact fieldFibre_dimension K L ρ
  have hc : Function.Bijective (GroundSections.constants q) :=
    GroundSections.constants_bijective_of_iso e q _ hg
      (FieldFibreSections.constants_bijective K L ρ)
  have hs := nativeH1_subsingleton_of_fieldIso K L q ρ e
  have hf : Module.Finite L (nativeStructureCohomology q 1) := by
    refine ⟨⟨∅, ?_⟩⟩
    ext x
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot,
      Submodule.mem_top, iff_true]
    exact Subsingleton.elim x 0
  exact {
    proper := hproper
    dimension := hdim
    constants := hc
    finiteH1 := hf
    genus := Module.finrank_zero_of_subsingleton
    nodal := atWorstNodal_transport e.symm q (by
      change e.inv ≫ q = _
      rw [Iso.inv_comp_eq]
      exact hg.symm) (field_atWorstNodal K L ρ) }
end FieldTransport

def globalSmoothChart (i : Fin 3) (j : Fin 4) :
    ProjectiveMarkedSmoothing.SmoothChart K
      (ProjectiveMarkedSmoothing.markChart
        (SmoothParameterChanges.labelPermutation i j)) ⟶ Total K :=
  ProjectiveMarkedSmoothing.smoothChartToFamily K
    (ProjectiveMarkedSmoothing.markChart (SmoothParameterChanges.labelPermutation i j)) ≫
      localInclusion K i

instance globalSmoothChart_open (i : Fin 3) (j : Fin 4) :
    IsOpenImmersion (globalSmoothChart K i j) := by
  dsimp only [globalSmoothChart]
  infer_instance

instance globalSmoothChart_smooth (i : Fin 3) (j : Fin 4) :
    Smooth (globalSmoothChart K i j ≫ projection K) := by
  have := ProjectiveMarkedSmoothing.smoothChart_smooth K
    (ProjectiveMarkedSmoothing.markChart (SmoothParameterChanges.labelPermutation i j))
  rw [globalSmoothChart, Category.assoc, local_triangle, ← Category.assoc]
  infer_instance

theorem globalSmoothChart_range (i : Fin 3) (j : Fin 4) :
    (globalSmoothChart K i j).opensRange ≤ (projection K).smoothLocus := by
  rintro _ ⟨x, rfl⟩
  change x ∈ globalSmoothChart K i j ⁻¹ᵁ (projection K).smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

theorem sectionMap_smoothRange (j : Fin 4) :
    Set.range (sectionMap K j) ⊆ ((projection K).smoothLocus : Set (Total K)) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, u, hu⟩ := (ThreePatchBase.openCover K).exists_eq x
  change Fin 3 at i
  change ↥(Patch K) at u
  change openPatch K i u = x at hu
  have hm : ProjectiveMarkedSmoothing.mark K
      (SmoothParameterChanges.labelPermutation i j) u ∈
        (ProjectiveMarkedSmoothing.smoothChartToFamily K
          (ProjectiveMarkedSmoothing.markChart
            (SmoothParameterChanges.labelPermutation i j))).opensRange := by
    change u ∈ ProjectiveMarkedSmoothing.mark K (SmoothParameterChanges.labelPermutation i j)
      ⁻¹ᵁ (ProjectiveMarkedSmoothing.smoothChartToFamily K
        (ProjectiveMarkedSmoothing.markChart
          (SmoothParameterChanges.labelPermutation i j))).opensRange
    rw [ProjectiveMarkedSmoothing.mark_preimage_smoothChart]
    trivial
  obtain ⟨v, hv⟩ := hm
  apply globalSmoothChart_range K i j
  refine ⟨v, ?_⟩
  change localInclusion K i (ProjectiveMarkedSmoothing.smoothChartToFamily K _ v) = _
  rw [hv]
  have h := congrArg (fun f : Patch K ⟶ Total K => f u) (sectionMap_original K i j)
  change sectionMap K j (openPatch K i u) =
    localInclusion K i (ProjectiveMarkedSmoothing.mark K _ u) at h
  rw [hu] at h
  exact h.symm

def globalSmoothSection (j : Fin 4) :
    SmoothSectionNeighbourhood (projection K) (sectionMap K j) := by
  let U := (projection K).smoothLocus
  let l := IsOpenImmersion.lift U.ι (sectionMap K j) (by
    simpa only [Scheme.Opens.range_ι] using sectionMap_smoothRange K j)
  have hs : Smooth (U.ι ≫ projection K) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self U
  exact {
    U := U
    j := U.ι
    sectionLift := l
    factor := IsOpenImmersion.lift_fac _ _ _
    smooth := hs }

/-- Every field is proved on the literal SAME global scheme, map and four sections. -/
def globalPrestable : PointedPrestableFamily (projectiveLine K) 0 4 where
  curve := Total K
  projection := projection K
  proper := inferInstance
  flat := inferInstance
  lfp := inferInstance
  connected := inferInstance
  reduced := inferInstance
  geometricFibres L _ y := fieldDataOfIso K L (pullback.snd (projection K) y)
    (inducedFieldMap K L y) (geometricFibreIso K L y) (geometricFibreIso_ground K L y)
  marks := sectionMap K
  section_eq := sectionMap_section K
  disjoint := sectionMap_disjoint K
  smoothMarks := globalSmoothSection K

end WP.Geometry.GlobalStability
