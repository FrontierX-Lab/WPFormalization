import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeBoundedRootMarker
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeConnectingOrbit
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeConditionalMarkedCatalogue

/-! Encode the actual refined old complement in the K.11 numerical
catalogue, keeping its physical lengths and the marked retained label. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Critical.DisjointPants

open Set Finset WP WP.External WP.Critical
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost
open scoped BigOperators ENNReal Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- When every new cuff meets the chosen fine component, all the new cuffs
belong to its same coarse component. This gives a bijection with the full
list of newly introduced physical slots. -/
def actualRefinedEdgeEquiv {n k m : ℕ} {D : MulticurveCutData n (k+m)}
    {E : MulticurveCutData n k} {ι : Fin k ↪ Fin (k+m)} (R : D.Gluing ι E)
    (v : Fin D.components) (hNew : ∀ e ∉ range ι, ∃ b : Fin 2, D.edgeVertex (e,b) = v) :
    RefinedComponent.Edge R (R.vertexMap v) ≃ {e : Fin (k+m) // e ∉ range ι} where
  toFun e := ⟨e.val,e.property.1⟩
  invFun e := ⟨e.val,e.property,by
    obtain ⟨b,hb⟩ := hNew e.val e.property
    fin_cases b
    · exact congrArg R.vertexMap hb
    · exact (R.deleted_same_vertex e.val e.property).trans (congrArg R.vertexMap hb)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem actual_refined_edge_count_and_length_sum {n k m : ℕ}
    {D : MulticurveCutData n (k+m)} {E : MulticurveCutData n k}
    {ι : Fin k ↪ Fin (k+m)} (R : D.Gluing ι E) (v : Fin D.components)
    (hNew : ∀ e ∉ range ι, ∃ b : Fin 2, D.edgeVertex (e,b) = v) (x : Fin (k+m) → ℝ) :
    let c := R.vertexMap v
    Fintype.card (RefinedComponent.Edge R c) = m ∧
      (∑ e, RefinedComponent.newLength R c x e) =
        ∑ e ∈ Finset.univ.filter (· ∉ range ι), x e := by
  let c := R.vertexMap v
  let F : Fin k ≃ {e : Fin (k+m) // e ∈ range ι} :=
    Equiv.ofBijective (fun i => ⟨ι i,⟨i,rfl⟩⟩) ⟨fun i j h => ι.injective (congrArg Subtype.val h),
      fun e => by obtain ⟨i,hi⟩ := e.property; exact ⟨i,Subtype.ext hi⟩⟩
  let Q := actualRefinedEdgeEquiv R v hNew
  refine ⟨?_,?_⟩
  · rw [Fintype.card_congr Q,Fintype.card_subtype_compl,←Fintype.card_congr F,Fintype.card_fin,
      Fintype.card_fin]
    omega
  · let I := (Fintype.equivFin (RefinedComponent.Edge R c)).symm.trans Q
    calc
      _ = ∑ e : {e : Fin (k+m) // e ∉ range ι}, x e.val := Fintype.sum_equiv I _ _ (fun _ => rfl)
      _ = _ := (Finset.sum_subtype _ (fun e => by simp) x).symm

/-- Every actual bounded root with its retained old half-side yields a
physical complement descriptor in exactly one of the numerical K.11
families. Its whole labelled WP numerator keeps the same old and new
length vectors. -/
theorem actual_refined_complement_orbit_has_conditional_marker {n k m : ℕ}
    {D : MulticurveCutData n (k+m)} {E : MulticurveCutData n k}
    {ι : Fin k ↪ Fin (k+m)} (R : D.Gluing ι E) (v : Fin D.components)
    (hD : ∀ a, Stable (D.genus a) (D.boundaryCount a)) (hOld : 2 ≤ E.genus (R.vertexMap v))
    (hEuler : complexity (D.genus v) (D.boundaryCount v) ≤ 1)
    (j : Fin k) (b : Fin 2) (hRetained : D.edgeVertex (ι j,b) = v)
    (hNew : ∀ e ∉ range ι, ∃ b : Fin 2, D.edgeVertex (e,b) = v) :
    let c := R.vertexMap v
    let ν := Fintype.card (RefinedComponent.Edge R c)
    let Q := RefinedComponent.descriptor R c
    ν = m ∧ ∃ o : T.Orbit (E.genus c) (E.boundaryCount c) ν,
      Nonempty (Q.Isomorphism (T.cut o)) ∧
      (Nonempty (NumericBadRoot (T.cut o) 1) ∨
        ∃ e : {p : Fin k × Fin 2 // E.edgeVertex p = c}, e.val.1 = j ∧
          cutOrbitHasFixedOldLeaf T o
            ⟨fun _ : Fin 1 => (Fintype.equivFin (E.Boundary c)) (Sum.inr e),fun i l _ => Subsingleton.elim i l⟩) ∧
      ∀ (L : Fin (E.boundaryCount c) → ℝ) (x : Fin ν → ℝ),
        (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ x i) →
        (∏ a, wpVolume G (Q.genus a) (Q.boundaryCount a) (markedLengths Q L x a)) =
          ∏ a, wpVolume G ((T.cut o).genus a) ((T.cut o).boundaryCount a)
            (markedLengths (T.cut o) L x a) := by
  dsimp only
  let c := R.vertexMap v
  let Q := RefinedComponent.descriptor R c
  have hStable := RefinedComponent.descriptor_stable R c hD
  obtain ⟨o,⟨I⟩⟩ := T.cut_realizes Q hStable (RefinedComponent.descriptor_connected R c)
    (RefinedComponent.descriptor_genus_euler R c)
  have hN := (actual_refined_edge_count_and_length_sum R v hNew (fun _ => 0)).1
  refine ⟨hN,o,⟨I⟩,?_,fun L x hL hx => marked_relative_cut_volume_eq I L x hL hx hStable⟩
  obtain ⟨_,a,ha,hGen,hThree,hMark⟩ := moving_edge_bounded_actual_root_conditional_marker D E R v hOld
    (hD v) hEuler j b hRetained hNew
  rcases hMark with hTwo | ⟨hOne,e,he,hLabel⟩
  · left
    apply Nonempty.map (rootEquiv I 1)
    refine ⟨a,?_,fun h => ?_⟩
    · rw [show Q.genus a = 0 from hGen, show Q.boundaryCount a = 3 from hThree]
      norm_num [WP.complexity]
    · have hd : CutGraphData.degree Q a = 2 := hTwo
      omega
  · right
    refine ⟨e,he,⟨I.vertexEquiv a,(I.genus_eq a).trans hGen,(I.degree_eq a).symm.trans hOne,?_⟩⟩
    intro i
    exact (I.cusp_eq _).symm.trans (congrArg I.vertexEquiv hLabel)

end WP.V5.Critical.DisjointPants
