import Papers.WP.Proof.Geometry.ActualGlobalBoundaryNodeNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace WP.Geometry.GlobalBoundary
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveZeroMarkedPoints
open ComponentStability GlobalFourMarked
section OriginalConic
variable (L : Type) [Field L]

theorem specialPoint_origin_disjoint (a : Fin 3) (ha : a ≠ 0) :
    Disjoint (Set.range (specialPoint L a)) (Set.range (NodeIntersection.projectiveOrigin L)) := by
  have h := specialPoints_pairwise_disjoint L ha
  change Disjoint (Set.range (specialPoint L a)) (Set.range (affinePoint L 0)) at h
  rw [affineZero_eq_origin] at h
  exact h

theorem point_not_other (b : Bool) (r : Spec (CommRingCat.of L) ⟶ projectiveLine L)
    (hr : Disjoint (Set.range r) (Set.range (NodeIntersection.projectiveOrigin L)))
    (z : Spec (CommRingCat.of L)) :
    (r ≫ componentMorphism L b) z ∉ Set.range (componentMorphism L (!b)) := by
  rintro ⟨x, hx⟩
  have H : IsPullback (NodeIntersection.projectiveOrigin L) (NodeIntersection.projectiveOrigin L)
      (componentMorphism L b) (componentMorphism L (!b)) := by
    cases b
    · exact NodeIntersection.global_isPullback L
    · exact (NodeIntersection.global_isPullback L).flip
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback H (r z) x hx.symm
  exact (Set.disjoint_left.mp hr) ⟨z, rfl⟩ ⟨w, hw⟩

theorem conicMark_component_iff (b : Bool) (j : Fin 4) (z : Spec (CommRingCat.of L)) :
    conicMark L j z ∈ Set.range (componentMorphism L b) ↔
      j = infinityLabel b ∨ j = movingLabel b := by
  constructor
  · intro h
    cases b with
    | false =>
      fin_cases j
      · exact Or.inl rfl
      · have hn := point_not_other L true (infinityPoint L)
          (specialPoint_origin_disjoint L 2 (by decide)) z
        rw [← conicMark_infinity L true] at hn
        exact (hn h).elim
      · have hn := point_not_other L true (affinePoint L 1)
          (specialPoint_origin_disjoint L 1 (by decide)) z
        rw [← conicMark_moving L true] at hn
        exact (hn h).elim
      · exact Or.inr rfl
    | true =>
      fin_cases j
      · have hn := point_not_other L false (infinityPoint L)
          (specialPoint_origin_disjoint L 2 (by decide)) z
        rw [← conicMark_infinity L false] at hn
        exact (hn h).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hn := point_not_other L false (affinePoint L 1)
          (specialPoint_origin_disjoint L 1 (by decide)) z
        rw [← conicMark_moving L false] at hn
        exact (hn h).elim
  · rintro (h | h)
    · rw [h, conicMark_infinity]
      exact ⟨infinityPoint L z, rfl⟩
    · rw [h, conicMark_moving]
      exact ⟨affinePoint L 1 z, rfl⟩

theorem conicMark_factor_iff (b : Bool) (j : Fin 4) :
    (∃ m : Spec (CommRingCat.of L) ⟶ projectiveLine L,
      m ≫ componentMorphism L b = conicMark L j) ↔ j = infinityLabel b ∨ j = movingLabel b := by
  constructor
  · rintro ⟨m, hm⟩
    apply (conicMark_component_iff L b j (groundPoint L)).mp
    exact ⟨m (groundPoint L), congrArg
      (fun f : Spec (CommRingCat.of L) ⟶ ProjectiveNode.conic L => f (groundPoint L)) hm⟩
  · rintro (h | h)
    · exact ⟨infinityPoint L, (conicMark_infinity L b).symm.trans (congrArg (conicMark L) h.symm)⟩
    · exact ⟨affinePoint L 1, (conicMark_moving L b).symm.trans (congrArg (conicMark L) h.symm)⟩

theorem node_conicMark_disjoint (j : Fin 4) :
    Disjoint (Set.range (nodeSection L)) (Set.range (conicMark L j)) := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, j = infinityLabel b ∨ j = movingLabel b := by
    fin_cases j <;> decide
  have hn (v : Spec (CommRingCat.of L)) :
      conicMark L j v ∉ Set.range (componentMorphism L (!b)) := by
    rcases hb with h | h
    · rw [h, conicMark_infinity]
      exact point_not_other L b _ (specialPoint_origin_disjoint L 2 (by decide)) v
    · rw [h, conicMark_moving]
      exact point_not_other L b _ (specialPoint_origin_disjoint L 1 (by decide)) v
  apply Set.disjoint_left.mpr
  rintro x ⟨u, hu⟩ ⟨v, hv⟩
  apply hn v
  refine ⟨NodeIntersection.projectiveOrigin L u, ?_⟩
  exact (congrArg (fun f : Spec (CommRingCat.of L) ⟶ ProjectiveNode.conic L => f u)
    (NodeIntersection.projectiveOrigin_to_node L (!b))).trans (hu.trans hv.symm)
theorem component_preimage_other (b : Bool) :
    componentMorphism L b ⁻¹' Set.range (componentMorphism L (!b)) =
      Set.range (NodeIntersection.projectiveOrigin L) := by
  have H : IsPullback (NodeIntersection.projectiveOrigin L) (NodeIntersection.projectiveOrigin L)
      (componentMorphism L b) (componentMorphism L (!b)) := by
    cases b
    · exact NodeIntersection.global_isPullback L
    · exact (NodeIntersection.global_isPullback L).flip
  ext x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback H x y hy.symm
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    refine ⟨NodeIntersection.projectiveOrigin L w, ?_⟩
    exact congrArg (fun f : Spec (CommRingCat.of L) ⟶ ProjectiveNode.conic L => f w)
      ((NodeIntersection.projectiveOrigin_to_node L (!b)).trans
        (NodeIntersection.projectiveOrigin_to_node L b).symm)

theorem component_preimage_marked (b : Bool) :
    componentMorphism L b ⁻¹' markedSet (conicMark L) =
      Set.range (affinePoint L 1) ∪ Set.range (infinityPoint L) := by
  have := componentMorphism_isClosedImmersion L b
  ext x
  constructor
  · rintro ⟨j, z, hz⟩
    have hj := (conicMark_component_iff L b j z).mp ⟨x, hz.symm⟩
    rcases hj with h | h
    · right
      refine ⟨z, ?_⟩
      apply (componentMorphism L b).injective
      rw [h, conicMark_infinity] at hz
      exact hz
    · left
      refine ⟨z, ?_⟩
      apply (componentMorphism L b).injective
      rw [h, conicMark_moving] at hz
      exact hz
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · refine ⟨movingLabel b, z, ?_⟩
      rw [conicMark_moving]
      exact congrArg (componentMorphism L b) hz
    · refine ⟨infinityLabel b, z, ?_⟩
      rw [conicMark_infinity]
      exact congrArg (componentMorphism L b) hz

theorem specialPoint_markedSet : markedSet (specialPoint L) =
    (Set.range (NodeIntersection.projectiveOrigin L) ∪ Set.range (affinePoint L 1)) ∪
      Set.range (infinityPoint L) := by
  ext x
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · left; left
      change x ∈ Set.range (affinePoint L 0) at hj
      rwa [affineZero_eq_origin] at hj
    · exact Or.inl (Or.inr hj)
    · exact Or.inr hj
  · rintro ((h | h) | h)
    · refine ⟨0, ?_⟩
      change x ∈ Set.range (affinePoint L 0)
      rwa [affineZero_eq_origin]
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem conic_specialSet_exact (b : Bool) :
    componentSpecialSet (conicMark L) (Set.range (componentMorphism L b))
      (componentMorphism L b) = markedSet (specialPoint L) := by
  rw [componentSpecialSet, Set.preimage_union, component_preimage_marked,
    conic_other_component_set, component_preimage_other, specialPoint_markedSet]
  ext x
  simp only [Set.mem_union]
  tauto

end OriginalConic

variable (K L : Type) [Field K] [Field L] (σ : K →+* L)

def LabelOn (i : Fin 3) (b : Bool) (j : Fin 4) : Prop :=
  ∃ m : Spec (CommRingCat.of L) ⟶ projectiveLine L, m ≫ component K L σ i b = mark K L σ i j

theorem labelOn_iff (i : Fin 3) (b : Bool) (j : Fin 4) : LabelOn K L σ i b j ↔
    SmoothParameterChanges.labelPermutation i j = infinityLabel b ∨
      SmoothParameterChanges.labelPermutation i j = movingLabel b := by
  rw [← conicMark_factor_iff L b (SmoothParameterChanges.labelPermutation i j)]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h := congrArg (fun f : Spec (CommRingCat.of L) ⟶ Fibre K L σ i =>
      f ≫ (conicIso K L σ i).hom) hm
    rw [Category.assoc, component_conicIso, mark_conicIso] at h
    exact h
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    apply (cancel_mono (conicIso K L σ i).hom).mp
    rw [Category.assoc, component_conicIso, mark_conicIso]
    exact hm

def labels (i : Fin 3) (b : Bool) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter (LabelOn K L σ i b)

theorem labels_eq (i : Fin 3) (b : Bool) : labels K L σ i b =
    {(SmoothParameterChanges.labelPermutation i).symm (infinityLabel b),
      (SmoothParameterChanges.labelPermutation i).symm (movingLabel b)} := by
  classical
  ext j
  simp only [labels, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  simpa only [Equiv.eq_symm_apply] using labelOn_iff K L σ i b j

theorem labels_table :
    (labels K L σ 0 false = {0, 3} ∧ labels K L σ 0 true = {1, 2}) ∧
    (labels K L σ 1 false = {0, 2} ∧ labels K L σ 1 true = {1, 3}) ∧
    (labels K L σ 2 false = {0, 1} ∧ labels K L σ 2 true = {2, 3}) := by
  repeat' constructor
  all_goals rw [labels_eq]; decide

theorem labels_card (i : Fin 3) (b : Bool) : (labels K L σ i b).card = 2 := by
  fin_cases i <;> cases b <;> rw [labels_eq] <;> decide

theorem partition_complete (i : Fin 3) :
    Disjoint (labels K L σ i false) (labels K L σ i true) ∧
      labels K L σ i false ∪ labels K L σ i true = Finset.univ := by
  fin_cases i <;> rw [labels_eq, labels_eq] <;> decide

def partition (i : Fin 3) : Finset (Finset (Fin 4)) :=
  {labels K L σ i false, labels K L σ i true}

theorem partitions_pairwise :
    Pairwise fun i j : Fin 3 => partition K L σ i ≠ partition K L σ j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  all_goals simp only [partition, labels_eq]; decide

theorem node_mark_disjoint (i : Fin 3) (j : Fin 4) :
    Disjoint (Set.range (node K L σ i)) (Set.range (mark K L σ i j)) := by
  have hd := node_conicMark_disjoint L (SmoothParameterChanges.labelPermutation i j)
  have hn : node K L σ i ≫ (conicIso K L σ i).hom = nodeSection L := by
    rw [node, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  apply (Set.disjoint_left.mp hd) (a := (conicIso K L σ i).hom (node K L σ i u))
  · exact ⟨u, (congrArg (fun f : Spec (CommRingCat.of L) ⟶ ProjectiveNode.conic L => f u) hn).symm⟩
  · exact ⟨v, (congrArg (fun f : Spec (CommRingCat.of L) ⟶ ProjectiveNode.conic L => f v)
      (mark_conicIso K L σ i j)).symm.trans (congrArg (conicIso K L σ i).hom hv)⟩

theorem component_specialSet_exact (i : Fin 3) (b : Bool) :
    componentSpecialSet (mark K L σ i) (Set.range (component K L σ i b))
      (component K L σ i b) = markedSet (specialPoint L) := by
  have h := componentSpecialSet_transport L (conicIso K L σ i) (mark K L σ i)
    (fun j => conicMark L (SmoothParameterChanges.labelPermutation i j))
      (mark_conicIso K L σ i) (Set.range (componentMorphism L b)) (component K L σ i b)
  rw [component_conicIso, GlobalStability.componentSpecialSet_reindex, ← component_range] at h
  exact h.symm.trans (conic_specialSet_exact L b)

theorem normalization_specialSet_exact (i : Fin 3) (b : Bool) :
    (ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b) ⁻¹'
      (normalizationCover K L σ i ⁻¹' (markedSet (mark K L σ i) ∪
        otherComponentSet (Set.range (component K L σ i b)))) = markedSet (specialPoint L) := by
  change (ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b ≫
    normalizationCover K L σ i) ⁻¹' _ = _
  rw [normalizationBranch_cover]
  exact component_specialSet_exact K L σ i b

@[reassoc] theorem normalizationCover_ground (i : Fin 3) : normalizationCover K L σ i ≫
    pullback.snd (projection K) (boundaryPoint K L σ i) =
      (ProjectiveNormalization.genericMap L).fromNormalization ≫
        ProjectiveNode.structureMorphism L := by
  rw [normalizationCover, Category.assoc, conicIso_inv_ground]

@[reassoc] theorem normalizationCover_toField (i : Fin 3) :
    normalizationCover K L σ i ≫ (toFieldIso K L σ i).hom =
      GeneralMarkedFibre.zeroNormalizationCover K L (zeroSpecialization K L σ)
        (zeroSpecialization_scalar K L σ) := by
  rw [normalizationCover, conicIso, Iso.trans_inv, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

@[reassoc] theorem normalizationPoint_ground (i : Fin 3) (b : Bool) (j : Fin 3) :
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b j ≫
      normalizationCover K L σ i ≫
        pullback.snd (projection K) (boundaryPoint K L σ i) = 𝟙 _ := by
  rw [normalizationCover_ground]
  exact ProjectiveNormalizationMarkedPoints.normalizationPoint_ground L b j

theorem nodePoint_as_section (i : Fin 3) :
    nodePoint K L σ i = node K L σ i (groundPoint L) := by
  have h := congrArg (fun f : Spec (CommRingCat.of L) ⟶ Fibre K L σ i => f (groundPoint L))
    (node_residue K L σ i)
  have hz : (Spec.map (CommRingCat.ofHom (NodeAlgebra.nodeResidue L).toRingHom))
      (groundPoint L) = Prestable.nodeOrigin L := by
    apply PrimeSpectrum.ext
    ext a
    rfl
  change nodeChart K L σ i ((Spec.map
    (CommRingCat.ofHom (NodeAlgebra.nodeResidue L).toRingHom)) (groundPoint L)) = _ at h
  rw [hz] at h
  exact h

theorem components_ne (i : Fin 3) :
    Set.range (component K L σ i false) ≠ Set.range (component K L σ i true) := by
  intro h
  have h' := congrArg (fun W => (conicIso K L σ i).hom '' W) h
  rw [component_range, component_range,
    Set.image_preimage_eq _ (ComponentStability.schemeIso_surjective (conicIso K L σ i)),
    Set.image_preimage_eq _ (ComponentStability.schemeIso_surjective (conicIso K L σ i))] at h'
  exact ComponentStability.branch_ranges_ne L false h'.symm

theorem boundary_prestable (i : Fin 3) : Prestable.PrestableFieldFibre
    (pullback.snd (projection K) (boundaryPoint K L σ i)) 0 :=
  (GlobalStability.globalStable K).prestable.geometricFibres L (boundaryPoint K L σ i)

theorem boundary_componentStable (i : Fin 3) : RationalComponentStable
    (pullback.snd (projection K) (boundaryPoint K L σ i)) (mark K L σ i) :=
  GlobalStability.globalField_componentStable K L (boundaryPoint K L σ i)

end WP.Geometry.GlobalBoundary
