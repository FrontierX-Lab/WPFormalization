import Papers.WP.Proof.Geometry.ActualGlobalConicFamily

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ThreePatchBase
namespace WP.Geometry.GlobalFourMarked
open ProjectiveNodeComponents ThreePatchBase SmoothParameterChanges
variable (K : Type) [Field K]

/-- The original local sections, reordered by the already proved actual permutations. -/
def localMark (i : Index) (j : Fin 4) : (baseDiagram K).obj i ⟶ (conicDiagram K).obj i :=
  match i with
  | none => ThreePatchTransitions.mark K 0 j
  | some i => ProjectiveMarkedSmoothing.mark K (labelPermutation i j)

@[reassoc] theorem localMark_ground (i : Index) (j : Fin 4) :
    localMark K i j ≫ localProjection K i = 𝟙 _ := by
  cases i with
  | none => exact ThreePatchTransitions.mark_ground K 0 j
  | some i => exact ProjectiveMarkedSmoothing.mark_snd K (labelPermutation i j)

@[reassoc] theorem localMark_common (i : Fin 3) (j : Fin 4) :
    toMarkedBase K i ≫ localMark K (some i) j =
      localMark K none j ≫ conicEmbedding K i := by
  change toMarkedBase K i ≫ ProjectiveMarkedSmoothing.mark K (labelPermutation i j) =
    ThreePatchTransitions.mark K 0 j ≫ (ThreePatchTransitions.transition K 0 i).hom ≫
      Prestable.familyToOriginal K (toMarkedBase K i)
  rw [ThreePatchTransitions.transition_mark_assoc]
  exact (Prestable.familyMark_toOriginal K (toMarkedBase K i) (labelPermutation i j)).symm

theorem sectionLocals_compatible (j : Fin 4) {i k : Index} (f : i ⟶ k) :
    (baseCover K).trans f ≫ localMark K k j ≫ colimit.ι (conicDiagram K) k =
      localMark K i j ≫ colimit.ι (conicDiagram K) i := by
  cases f with
  | id i =>
    change (𝟙 _) ≫ (localMark K i j ≫ colimit.ι (conicDiagram K) i) = _
    exact Category.id_comp _
  | init i =>
    change toMarkedBase K i ≫ localMark K (some i) j ≫
      colimit.ι (conicDiagram K) (some i) = _
    rw [← Category.assoc, localMark_common, Category.assoc]
    exact congrArg (fun g => localMark K none j ≫ g)
      (colimit.w (conicDiagram K) (WidePushoutShape.Hom.init i))

/-- Four actual morphisms descend, using whole-scheme compatibility of the original marks. -/
def sectionMap (j : Fin 4) : projectiveLine K ⟶ Total K :=
  (baseCover K).glueMorphismsOfLocallyDirected
    (fun i => localMark K i j ≫ colimit.ι (conicDiagram K) i) (sectionLocals_compatible K j)

@[reassoc] theorem sectionMap_local (i : Index) (j : Fin 4) :
    baseEmbedding K i ≫ sectionMap K j =
      localMark K i j ≫ colimit.ι (conicDiagram K) i :=
  (baseCover K).map_glueMorphismsOfLocallyDirected _ (sectionLocals_compatible K j) i

/-- Original local sections are recovered on each of the three actual patches. -/
@[reassoc] theorem sectionMap_original (i : Fin 3) (j : Fin 4) :
    openPatch K i ≫ sectionMap K j =
      ProjectiveMarkedSmoothing.mark K (labelPermutation i j) ≫ localInclusion K i :=
  sectionMap_local K (some i) j

@[reassoc] theorem sectionMap_originalRaw (i : Fin 3) (j : Fin 4) :
    ProjectiveMarkedSmoothing.mark K j ≫ localInclusion K i =
      openPatch K i ≫ sectionMap K ((labelPermutation i).symm j) := by
  rw [sectionMap_original, Equiv.apply_symm_apply]

@[reassoc] theorem sectionMap_section (j : Fin 4) : sectionMap K j ≫ projection K = 𝟙 _ := by
  apply (baseCover K).hom_ext
  intro i
  rw [← Category.assoc, sectionMap_local, Category.assoc]
  change localMark K i j ≫ colimit.ι (relativeData K).functor i ≫
    (relativeData K).toBase = baseEmbedding K i ≫ 𝟙 _
  rw [(relativeData K).ι_toBase, ← Category.assoc]
  change (localMark K i j ≫ localProjection K i) ≫ baseEmbedding K i = _
  rw [localMark_ground, Category.id_comp, Category.comp_id]

/-- The full section pullback agrees with the literal original local mark. -/
theorem sectionMap_localPullback (i : Fin 3) (j : Fin 4) :
    pullback.lift (openPatch K i ≫ sectionMap K j) (𝟙 _)
      (by rw [Category.assoc, sectionMap_section, Category.comp_id, Category.id_comp]) =
      ProjectiveMarkedSmoothing.mark K (labelPermutation i j) ≫ (localPullbackIso K i).hom := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, localPullbackIso_total, sectionMap_original]
  · rw [pullback.lift_snd, Category.assoc, localPullbackIso_ground]
    exact (ProjectiveMarkedSmoothing.mark_snd K (labelPermutation i j)).symm

/-- The descended four sections remain pairwise disjoint on the whole glued scheme. -/
theorem sectionMap_disjoint (a b : Fin 4) (hab : a ≠ b) :
    Disjoint (Set.range (sectionMap K a)) (Set.range (sectionMap K b)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have hs (c : Fin 4) (w : projectiveLine K) :
      projection K (sectionMap K c w) = w := by
    change (sectionMap K c ≫ projection K) w = w
    rw [sectionMap_section]
    rfl
  have hxy : y = x := (hs b y).symm.trans
    ((congrArg (projection K) hy).trans (hs a x))
  subst y
  obtain ⟨i, u, hu⟩ := (ThreePatchBase.openCover K).exists_eq x
  change Fin 3 at i
  change ↥(Patch K) at u
  change openPatch K i u = x at hu
  have hl (c : Fin 4) : localInclusion K i
      (ProjectiveMarkedSmoothing.mark K (labelPermutation i c) u) = sectionMap K c x := by
    change (ProjectiveMarkedSmoothing.mark K (labelPermutation i c) ≫ localInclusion K i) u = _
    rw [← sectionMap_original]
    change sectionMap K c (openPatch K i u) = _
    rw [hu]
  have hc := (localInclusion K i).injective ((hl b).trans (hy.trans (hl a).symm))
  have hneq : labelPermutation i a ≠ labelPermutation i b :=
    fun h => hab ((labelPermutation i).injective h)
  exact (Set.disjoint_left.mp (ProjectiveMarkedSmoothing.marks_disjoint K
    (labelPermutation i a) (labelPermutation i b) hneq)) ⟨u, rfl⟩ ⟨u, hc⟩

end WP.Geometry.GlobalFourMarked
