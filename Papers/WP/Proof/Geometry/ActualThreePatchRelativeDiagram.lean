import Papers.WP.Proof.Geometry.ThreePatchBaseOverlaps
import Papers.WP.Proof.Geometry.ActualThreePatchMarkedTransitions
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ThreePatchBase
namespace WP.Geometry.GlobalFourMarked
open ProjectiveNodeComponents ThreePatchBase SmoothParameterChanges
variable (K : Type) [Field K]

abbrev Index := WidePushoutShape (Fin 3)

abbrev baseDiagram : Index ⥤ Scheme.{0} :=
  WidePushoutShape.wideSpan (Common K) (fun _ => Patch K) (toMarkedBase K)

def baseEmbedding : (i : Index) → (baseDiagram K).obj i ⟶ projectiveLine K
  | none => commonToLine K
  | some i => openPatch K i

@[reassoc] theorem baseDiagram_embedding {i j : Index} (f : i ⟶ j) :
    (baseDiagram K).map f ≫ baseEmbedding K j = baseEmbedding K i := by
  cases f with
  | id i =>
    change (𝟙 _) ≫ baseEmbedding K i = _
    exact Category.id_comp _
  | init i => exact common_triangle K i

instance baseEmbedding_open (i : Index) : IsOpenImmersion (baseEmbedding K i) := by
  cases i <;> dsimp only [baseEmbedding] <;> infer_instance

/-- The three actual base patches, refined by their genuine common overlap. -/
abbrev baseCover : (projectiveLine K).OpenCover where
  I₀ := Index
  X := (baseDiagram K).obj
  f := baseEmbedding K
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    · intro x
      obtain ⟨i, q, hq⟩ := (ThreePatchBase.openCover K).exists_eq x
      exact ⟨some i, q, hq⟩
    · intro i
      infer_instance

@[reducible] instance baseCover_category : SmallCategory (baseCover K).I₀ :=
  inferInstanceAs (SmallCategory Index)

instance baseCover_thin : Quiver.IsThin (baseCover K).I₀ :=
  inferInstanceAs (Quiver.IsThin Index)

instance baseCover_locallyDirected : (baseCover K).LocallyDirected where
  trans := (baseDiagram K).map
  trans_id := (baseDiagram K).map_id
  trans_comp := (baseDiagram K).map_comp
  w := baseDiagram_embedding K
  directed {i j} x := by
    change Index at i j
    cases i with
    | none =>
      cases j with
      | none =>
        let y := (pullback.fst (baseEmbedding K none) (baseEmbedding K none)) x
        refine ⟨none, 𝟙 _, 𝟙 _, y, ?_⟩
        apply (pullback.fst (baseEmbedding K none) (baseEmbedding K none)).injective
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
        rfl
      | some j =>
        let y := (pullback.fst (baseEmbedding K none) (baseEmbedding K (some j))) x
        refine ⟨none, 𝟙 _, WidePushoutShape.Hom.init j, y, ?_⟩
        apply (pullback.fst (baseEmbedding K none) (baseEmbedding K (some j))).injective
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
        rfl
    | some i =>
      cases j with
      | none =>
        let y := (pullback.snd (baseEmbedding K (some i)) (baseEmbedding K none)) x
        refine ⟨none, WidePushoutShape.Hom.init i, 𝟙 _, y, ?_⟩
        apply (pullback.snd (baseEmbedding K (some i)) (baseEmbedding K none)).injective
        rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
        rfl
      | some j =>
        by_cases hij : i = j
        · subst j
          let y := (pullback.fst (baseEmbedding K (some i)) (baseEmbedding K (some i))) x
          refine ⟨some i, 𝟙 _, 𝟙 _, y, ?_⟩
          apply (pullback.fst (baseEmbedding K (some i)) (baseEmbedding K (some i))).injective
          rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
          rfl
        · change ↥(pullback (openPatch K i) (openPatch K j)) at x
          let e := (overlap_isPullback K i j hij).isoPullback
          refine ⟨none, WidePushoutShape.Hom.init i, WidePushoutShape.Hom.init j, e.inv x, ?_⟩
          have he : pullback.lift (toMarkedBase K i) (toMarkedBase K j)
              (by rw [ThreePatchBase.common_triangle, ThreePatchBase.common_triangle]) = e.hom := by
            apply pullback.hom_ext
            · rw [pullback.lift_fst]
              exact (overlap_isPullback K i j hij).isoPullback_hom_fst.symm
            · rw [pullback.lift_snd]
              exact (overlap_isPullback K i j hij).isoPullback_hom_snd.symm
          change (pullback.lift (toMarkedBase K i) (toMarkedBase K j) _) (e.inv x) = x
          rw [he]
          exact Scheme.inv_hom_apply e x
  property_trans {i j} f := by
    cases f with
    | id i => change IsOpenImmersion (𝟙 _); infer_instance
    | init i => change IsOpenImmersion (toMarkedBase K i); infer_instance

/-- Each arrow is the proved transition followed by its original Cartesian projection. -/
def conicEmbedding (i : Fin 3) : Curve K 0 ⟶ ProjectiveMarkedSmoothing.Family K :=
  (ThreePatchTransitions.transition K 0 i).hom ≫ Prestable.familyToOriginal K (toMarkedBase K i)

@[reassoc] theorem conicEmbedding_ground (i : Fin 3) : conicEmbedding K i ≫
    ProjectiveMarkedSmoothing.structureMorphism K =
      Prestable.familyProjection K (toMarkedBase K 0) ≫ toMarkedBase K i := by
  rw [conicEmbedding, Category.assoc]
  change (ThreePatchTransitions.transition K 0 i).hom ≫
    pullback.fst _ _ ≫ ProjectiveMarkedSmoothing.structureMorphism K = _
  rw [pullback.condition, ← Category.assoc]
  exact congrArg (fun f => f ≫ toMarkedBase K i) (ThreePatchTransitions.transition_ground K 0 i)

/-- The conic arrows are themselves genuine Cartesian restrictions. -/
theorem conicEmbedding_isPullback (i : Fin 3) :
    IsPullback (conicEmbedding K i) (Prestable.familyProjection K (toMarkedBase K 0))
      (ProjectiveMarkedSmoothing.structureMorphism K) (toMarkedBase K i) := by
  apply (IsPullback.of_hasPullback (ProjectiveMarkedSmoothing.structureMorphism K)
    (toMarkedBase K i)).of_iso' (ThreePatchTransitions.transition K 0 i)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id]
    exact ThreePatchTransitions.transition_ground K 0 i
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

abbrev conicDiagram : Index ⥤ Scheme.{0} :=
  WidePushoutShape.wideSpan (Curve K 0) (fun _ => ProjectiveMarkedSmoothing.Family K)
    (conicEmbedding K)

def localProjection : (i : Index) → (conicDiagram K).obj i ⟶ (baseDiagram K).obj i
  | none => Prestable.familyProjection K (toMarkedBase K 0)
  | some _ => ProjectiveMarkedSmoothing.structureMorphism K

/-- This is an actual instance over the actual cover, with no gluing fields assumed. -/
def relativeData : (baseCover K).RelativeGluingData where
  functor := conicDiagram K
  natTrans :=
    { app := localProjection K
      naturality := by
        intro i j f
        cases f with
        | id i =>
          change (𝟙 _) ≫ localProjection K i = localProjection K i ≫ (𝟙 _)
          simp only [Category.id_comp, Category.comp_id]
        | init i => exact conicEmbedding_ground K i }
  equifibered := by
    intro i j f
    cases f with
    | id i => exact IsPullback.of_id_fst
    | init i => exact conicEmbedding_isPullback K i

end WP.Geometry.GlobalFourMarked
