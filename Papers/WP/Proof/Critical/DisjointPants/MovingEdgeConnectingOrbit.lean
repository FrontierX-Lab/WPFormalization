import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeRefinedComponent
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeTwoFixedEndsIntegral
import Papers.WP.Proof.Critical.CutSingleRootStar

/-! The actual connecting cut belongs to the same fixed-pair orbit used in
the conditional numerical integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Critical.DisjointPants

open Set Finset WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.MovingEdgeBoundaryCost
open scoped BigOperators Classical ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The marked orbit readout preserves the entire volume product on each
fixed old boundary vector. A side flip keeps the length of the new edge. -/
theorem marked_relative_cut_volume_eq {N m : ℕ} {D E : MulticurveCutData N m}
    (I : D.Isomorphism E) (L : Fin N → ℝ) (x : Fin m → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hx : ∀ i, 0 ≤ x i)
    (hD : ∀ a, Stable (D.genus a) (D.boundaryCount a)) :
    (∏ a, wpVolume G (D.genus a) (D.boundaryCount a) (markedLengths D L x a)) =
    ∏ a, wpVolume G (E.genus a) (E.boundaryCount a) (markedLengths E L x a) := by
  have hPos (Q : MulticurveCutData N m) (a : Fin Q.components) (j : Fin (Q.boundaryCount a)) :
      0 ≤ markedLengths Q L x a j := by
    unfold markedLengths
    split
    · exact hL _
    · exact hx _
  apply Fintype.prod_equiv I.vertexEquiv
  intro a
  let b := I.vertexEquiv a
  let J := I.boundaryIndexEquiv a
  have hMarked : markedLengths E L x b ∘ J = markedLengths D L x a := by
    funext j
    let d := (Fintype.equivFin (D.Boundary a)).symm j
    have hMap : (Fintype.equivFin (E.Boundary b)).symm (J j) = I.boundaryEquiv a d :=
      (Fintype.equivFin (E.Boundary b)).symm_apply_apply _
    change (markedLengths E L x b) (J j) = _
    unfold markedLengths
    rw [hMap,show (Fintype.equivFin (D.Boundary a)).symm j = d from rfl]
    rcases d with c | c <;> rfl
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (hD a) (hPos D a),
    WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (I.stable hD b) (hPos E b),I.genus_eq]
  rw [←hMarked]
  exact boundaryVolumeModel_reindex P (D.genus a) _ _ _ J

private theorem one_edge_marked_planar_leaf {N : ℕ} (Q : MulticurveCutData N 1)
    (a : Fin Q.components) (hg : Q.genus a = 0) (hd : CutGraphData.degree Q a = 1)
    (hCusp : CutGraphData.cuspCount Q a = 2) : PantsLeafData Q 0 a := by
  obtain ⟨⟨i,b⟩,hb,hOnly⟩ := CutGraphData.degree_one_unique_halfEdge Q a hd
  have hi : i = 0 := Fin.eq_zero i
  subst i
  have hOther : Q.edgeVertex (0,b.rev) ≠ a := by
    intro h
    have he := congrArg Prod.snd (hOnly (0,b.rev) h)
    fin_cases b <;> simp at he
  have hCount : (Q.cuspSet {a}).card = 2 := by
    simpa only [CutGraphData.cuspCount,MulticurveCutData.cuspSet,
      Finset.mem_singleton,Fintype.card_subtype] using hCusp
  refine ⟨hg,hCount,?_,?_⟩
  · ext j
    rw [Fin.eq_zero j]
    fin_cases b <;>
      simp_all [MulticurveCutData.internalEdges]
  · ext j
    rw [Fin.eq_zero j]
    fin_cases b <;>
      simp_all [MulticurveCutData.crossingEdges,Xor]

/-- On the original component the two marked ends become exactly the
specified labels of the one-edge orbit. The relative graph is the actual
forgotten-cut descriptor of the original augmentation. -/
theorem connecting_descriptor_fixed_pair_one_edge_orbit {n k : ℕ}
    {D : MulticurveCutData n (k+1)} {E : MulticurveCutData n k}
    {ι : Fin k ↪ Fin (k+1)} (R : D.Gluing ι E) (c : Fin E.components)
    (hD : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (a : Fin (RefinedComponent.descriptor R c).components)
    (e : Fin 2 ↪ Fin (E.boundaryCount c))
    (hGen : (RefinedComponent.descriptor R c).genus a = 0)
    (hDegree : CutGraphData.degree (RefinedComponent.descriptor R c) a = 1)
    (hCusp : CutGraphData.cuspCount (RefinedComponent.descriptor R c) a = 2)
    (hLabels : ∀ i, (RefinedComponent.descriptor R c).cuspVertex (e i) = a) :
    ∃ hOne : Fintype.card (RefinedComponent.Edge R c) = 1,
      ∃ o : T.Orbit (E.genus c) (E.boundaryCount c) 1,
        fixedPairOneEdgeOrbit T e o ∧
        let Q₁ : MulticurveCutData (E.boundaryCount c) 1 := hOne ▸ RefinedComponent.descriptor R c
        Nonempty (Q₁.Isomorphism (T.cut o)) ∧
        ∀ (L : Fin (E.boundaryCount c) → ℝ) (x : Fin 1 → ℝ),
          (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ x i) →
          (∏ a, wpVolume G (Q₁.genus a) (Q₁.boundaryCount a) (markedLengths Q₁ L x a)) =
          ∏ a, wpVolume G ((T.cut o).genus a) ((T.cut o).boundaryCount a)
            (markedLengths (T.cut o) L x a) := by
  classical
  let N := E.boundaryCount c
  let j := Fintype.card (RefinedComponent.Edge R c)
  let Q := RefinedComponent.descriptor R c
  have hPos : 0 < j := by
    obtain ⟨edge,_,_⟩ := CutGraphData.degree_one_unique_halfEdge Q a hDegree
    exact Nat.zero_lt_of_lt edge.1.isLt
  let F : Fin k ≃ {i : Fin (k+1) // i ∈ Set.range ι} :=
    Equiv.ofBijective (fun i => ⟨ι i,⟨i,rfl⟩⟩)
      ⟨fun i j h => ι.injective (congrArg Subtype.val h),fun i => by
        obtain ⟨j,hj⟩ := i.property
        exact ⟨j,Subtype.ext hj⟩⟩
  have hForgotten : Fintype.card {i : Fin (k+1) // i ∉ Set.range ι} = 1 := by
    rw [Fintype.card_subtype_compl,←Fintype.card_congr F,Fintype.card_fin,Fintype.card_fin]
    omega
  have hLe : j ≤ 1 := by
    rw [←hForgotten]
    exact Fintype.card_le_of_injective (fun f : RefinedComponent.Edge R c =>
      (⟨f.val,f.property.1⟩ : {i : Fin (k+1) // i ∉ Set.range ι}))
      (fun _ _ h => Subtype.ext
        (congrArg (fun j : {i : Fin (k+1) // i ∉ Set.range ι} => j.val) h))
  have hj : j = 1 := by omega
  refine ⟨hj,?_⟩
  have hRecord {m : ℕ} (hm : m = 1) (C : MulticurveCutData N m)
      (b : Fin C.components) (hSt : ∀ i, Stable (C.genus i) (C.boundaryCount i))
      (hCon : C.ConnectedWithin Finset.univ)
      (hEuler : (∑ i,C.genus i)+m+1=E.genus c+C.components)
      (hg : C.genus b = 0) (hd : CutGraphData.degree C b = 1)
      (hC : CutGraphData.cuspCount C b = 2) (hLab : ∀ i, C.cuspVertex (e i) = b) :
      ∃ o : T.Orbit (E.genus c) N 1, fixedPairOneEdgeOrbit T e o ∧
        let Q₁ : MulticurveCutData N 1 := hm ▸ C
        Nonempty (Q₁.Isomorphism (T.cut o)) ∧
        ∀ (L : Fin N → ℝ) (x : Fin 1 → ℝ), (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ x i) →
          (∏ a, wpVolume G (Q₁.genus a) (Q₁.boundaryCount a) (markedLengths Q₁ L x a)) =
          ∏ a, wpVolume G ((T.cut o).genus a) ((T.cut o).boundaryCount a)
            (markedLengths (T.cut o) L x a) := by
    subst m
    have hLeaf : PantsLeafData C 0 b := one_edge_marked_planar_leaf C b hg hd hC
    obtain ⟨o,⟨I⟩⟩ := T.cut_realizes C hSt hCon hEuler
    let v := I.vertexEquiv b
    have he : I.vertices {b} = {v} := by simp [MulticurveCutData.Isomorphism.vertices,v]
    have hv : PantsLeafData (T.cut o) 0 v := by
      refine ⟨(I.genus_eq b).trans hLeaf.genus_zero,?_,?_,?_⟩
      · rw [←he,I.cuspSet_vertices]
        exact hLeaf.two_cusps
      · rw [←he,I.internalEdges_vertices]
        exact hLeaf.no_internal
      · rw [←he,I.crossingEdges_vertices]
        exact hLeaf.crossing
    exact ⟨o,⟨v,hv,fun i => (I.cusp_eq _).symm.trans (congrArg I.vertexEquiv (hLab i))⟩,
      ⟨I⟩,fun L x hL hx => marked_relative_cut_volume_eq I L x hL hx hSt⟩
  exact hRecord hj Q a (RefinedComponent.descriptor_stable R c hD)
    (RefinedComponent.descriptor_connected R c) (RefinedComponent.descriptor_genus_euler R c)
    hGen hDegree hCusp hLabels

end WP.V5.Critical.DisjointPants
