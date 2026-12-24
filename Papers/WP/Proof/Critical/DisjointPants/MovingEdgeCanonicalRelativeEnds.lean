import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeRelativeCatalogue

/-! Identify the marked positive old-boundary labels of the actual
refined complement with the labels in its fixed-length WP kernel. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Critical.DisjointPants

open Set Finset WP WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost
open scoped BigOperators ENNReal Classical

private theorem old_label_of_length_reindex {n k N : ℕ} (E : MulticurveCutData n k)
    (c : Fin E.components) (hr : k ≤ N) (Z : Fin N ≃ Fin (E.boundaryCount c))
    (hZ : ∀ x : Fin k → ℝ, E.boundaryLengths x c ∘ Z = activeBoundaryLengths hr x)
    (p : {e : Fin k × Fin 2 // E.edgeVertex e = c}) :
    Z (Fin.castLE hr p.val.1) = Fintype.equivFin (E.Boundary c) (Sum.inr p) := by
  let j := Fintype.equivFin (E.Boundary c) (Sum.inr p)
  let e := Z.symm j
  let x (i : Fin k) : ℝ := if i = p.val.1 then 1 else 0
  have h := congrFun (hZ x) e
  change E.boundaryLengths x c (Z e) = activeBoundaryLengths hr x e at h
  have hJ : E.boundaryLengths x c (Z e) = 1 := by
    rw [show Z e = j from Z.apply_symm_apply _]
    unfold MulticurveCutData.boundaryLengths
    rw [show (Fintype.equivFin (E.Boundary c)).symm j = Sum.inr p from Equiv.symm_apply_apply _ _]
    simp [x]
  have hX : activeBoundaryLengths hr x e = if Fin.castLE hr p.val.1 = e then 1 else 0 := by
    unfold activeBoundaryLengths
    rw [Finset.sum_eq_single p.val.1]
    · simp [x]
    · intro b _ hb
      simp [x,hb]
    · simp
  rw [hJ,hX] at h
  split_ifs at h with he
  · rw [he,Z.apply_symm_apply]
  · norm_num at h

def reindexRelativeEnds {N M ν : ℕ} (D : MulticurveCutData M ν)
    (Z : Fin N ≃ Fin M) : MulticurveCutData N ν where
  components := D.components
  genus := D.genus
  cuspVertex := D.cuspVertex ∘ Z
  edgeVertex := D.edgeVertex

private def reindexedEndEquiv {N M ν : ℕ} (D : MulticurveCutData M ν) (Z : Fin N ≃ Fin M)
    (a : Fin D.components) :
    {i : Fin N // (reindexRelativeEnds D Z).cuspVertex i = a} ≃ {j : Fin M // D.cuspVertex j = a} :=
  Z.subtypeEquiv (by intro i; rfl)

private def reindexedBoundaryEquiv {N M ν : ℕ} (D : MulticurveCutData M ν)
    (Z : Fin N ≃ Fin M) (a : Fin D.components) :
    (reindexRelativeEnds D Z).Boundary a ≃ D.Boundary a :=
  Equiv.sumCongr (reindexedEndEquiv D Z a) (Equiv.refl _)

private theorem reindexRelativeEnds_boundaryCount {N M ν : ℕ} (D : MulticurveCutData M ν)
    (Z : Fin N ≃ Fin M) (a : Fin D.components) :
    (reindexRelativeEnds D Z).boundaryCount a = D.boundaryCount a :=
  Fintype.card_congr (reindexedBoundaryEquiv D Z a)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

private theorem reindex_relative_volume {N M ν : ℕ} (D : MulticurveCutData M ν)
    (Z : Fin N ≃ Fin M) (L : Fin N → ℝ) (x : Fin ν → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hx : ∀ j, 0 ≤ x j)
    (hD : ∀ a, Stable (D.genus a) (D.boundaryCount a)) :
    let E := reindexRelativeEnds D Z
    (∏ a, wpVolume G (E.genus a) (E.boundaryCount a) (markedLengths E L x a)) =
      ∏ a, wpVolume G (D.genus a) (D.boundaryCount a) (markedLengths D (L ∘ Z.symm) x a) := by
  dsimp only
  let E := reindexRelativeEnds D Z
  apply Finset.prod_congr rfl
  intro a _
  let J := (Fintype.equivFin (E.Boundary a)).symm.trans
    ((reindexedBoundaryEquiv D Z a).trans (Fintype.equivFin (D.Boundary a)))
  have hS : Stable (E.genus a) (E.boundaryCount a) := by
    rw [reindexRelativeEnds_boundaryCount D Z a]
    exact hD a
  have hX : markedLengths E L x a = markedLengths D (L ∘ Z.symm) x a ∘ J := by
    funext j
    rw [Function.comp_apply]
    unfold markedLengths
    rw [show (Fintype.equivFin (D.Boundary a)).symm (J j) =
      reindexedBoundaryEquiv D Z a ((Fintype.equivFin (E.Boundary a)).symm j) from Equiv.symm_apply_apply _ _]
    cases (Fintype.equivFin (E.Boundary a)).symm j with
    | inl c =>
        change L c.val = L (Z.symm (Z c.val))
        rw [Z.symm_apply_apply]
    | inr e => rfl
  have hNonneg {d : ℕ} (K : MulticurveCutData d ν) (L' : Fin d → ℝ) (h' : ∀ j, 0 ≤ L' j)
      (b : Fin K.components) :
      ∀ j, 0 ≤ markedLengths K L' x b j := by
    intro j
    unfold markedLengths
    split
    · exact h' _
    · exact hx _
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hS (hNonneg E L hL a),
    WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (hD a)
      (hNonneg D (L ∘ Z.symm) (fun i => hL _) a),hX]
  exact boundaryVolumeModel_reindex P (D.genus a) _ _ _ J

/-- The actual relative refinement has the original normalized complement
length vector with the approached cuff occupying exactly its marked
canonical slot. The old labels are transported before taking volumes. -/
theorem actual_refined_complement_canonical_conditional_orbit {g n k m N : ℕ}
    {D : MulticurveCutData n (k+m)} {E : MulticurveCutData n k}
    {ι : Fin k ↪ Fin (k+m)} (R : D.Gluing ι E) (v : Fin D.components)
    (hD : ∀ a, Stable (D.genus a) (D.boundaryCount a))
    (hg : 2 ≤ g) (hGenus : E.genus (R.vertexMap v) = g)
    (hEuler : complexity (D.genus v) (D.boundaryCount v) ≤ 1)
    (j : Fin k) (b : Fin 2) (hRetained : D.edgeVertex (ι j,b) = v)
    (hNew : ∀ e ∉ range ι, ∃ b : Fin 2, D.edgeVertex (e,b) = v)
    (hr : k ≤ N) (Z : Fin N ≃ Fin (E.boundaryCount (R.vertexMap v)))
    (hZ : ∀ s : Fin k → ℝ, E.boundaryLengths s (R.vertexMap v) ∘ Z = activeBoundaryLengths hr s) :
    let c := R.vertexMap v
    let ν := Fintype.card (RefinedComponent.Edge R c)
    let Q := RefinedComponent.descriptor R c
    ν = m ∧ ∃ o : T.Orbit g N ν,
      Nonempty ((reindexRelativeEnds Q Z).Isomorphism (T.cut o)) ∧
      (Nonempty (NumericBadRoot (T.cut o) 1) ∨
        cutOrbitHasFixedOldLeaf T o
          ⟨fun _ : Fin 1 => Fin.castLE hr j,fun i l _ => Subsingleton.elim i l⟩) ∧
      ∀ y : Fin (k+m) → ℝ, (∀ i, 0 ≤ y i) →
        (∏ a, wpVolume G (Q.genus a) (Q.boundaryCount a)
          (markedLengths Q (E.boundaryLengths (y ∘ ι) c) (RefinedComponent.newLength R c y) a)) =
          ∏ a, wpVolume G ((T.cut o).genus a) ((T.cut o).boundaryCount a)
            (markedLengths (T.cut o) (activeBoundaryLengths hr (y ∘ ι)) (RefinedComponent.newLength R c y) a) := by
  dsimp only
  let c := R.vertexMap v
  let Q := RefinedComponent.descriptor R c
  let Q' := reindexRelativeEnds Q Z
  have hStable := RefinedComponent.descriptor_stable R c hD
  have hStable' (a : Fin Q'.components) : Stable (Q'.genus a) (Q'.boundaryCount a) := by
    rw [reindexRelativeEnds_boundaryCount Q Z a]
    exact hStable a
  have he := RefinedComponent.descriptor_genus_euler R c
  rw [hGenus] at he
  obtain ⟨o,⟨I⟩⟩ := T.cut_realizes Q' hStable' (RefinedComponent.descriptor_connected R c) he
  have hN := (actual_refined_edge_count_and_length_sum R v hNew (fun _ => 0)).1
  refine ⟨hN,o,⟨I⟩,?_,?_⟩
  · obtain ⟨_,a,ha,hGen,hThree,hMark⟩ := moving_edge_bounded_actual_root_conditional_marker D E R v
      (hGenus.symm ▸ hg) (hD v) hEuler j b hRetained hNew
    rcases hMark with hTwo | ⟨hOne,e,he,hLabel⟩
    · left
      apply Nonempty.map (rootEquiv I 1)
      refine ⟨a,?_,fun h => ?_⟩
      · rw [reindexRelativeEnds_boundaryCount Q Z a, show Q'.genus a = 0 from hGen,
          show Q.boundaryCount a = 3 from hThree]
        norm_num [WP.complexity]
      · have hd : CutGraphData.degree Q' a = 2 := hTwo
        omega
    · right
      refine ⟨I.vertexEquiv a,(I.genus_eq a).trans hGen,(I.degree_eq a).symm.trans hOne,?_⟩
      intro i
      have hI := old_label_of_length_reindex E c hr Z hZ e
      rw [he] at hI
      apply (I.cusp_eq _).symm.trans
      change I.vertexEquiv (Q.cuspVertex (Z (Fin.castLE hr j))) = I.vertexEquiv a
      rw [hI,hLabel]
  · intro y hy
    let L := activeBoundaryLengths hr (y ∘ ι)
    let x := RefinedComponent.newLength R c y
    have hL : ∀ i,0 ≤ L i := activeBoundaryLengths_nonneg hr _ (fun i => hy (ι i))
    have hx : ∀ i,0 ≤ x i := fun i => hy _
    have hY : L ∘ Z.symm = E.boundaryLengths (y ∘ ι) c := by
      funext i
      have h := congrFun (hZ (y ∘ ι)) (Z.symm i)
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h.symm
    have hA := reindex_relative_volume (G:=G) Q Z L x hL hx hStable
    dsimp only at hA
    rw [hY] at hA
    exact hA.symm.trans (marked_relative_cut_volume_eq I L x hL hx hStable')

/-- The actual old labels on the complement. The first `k` slots are
its retained marked waists and the later slots enumerate its original
surviving labelled cusps. -/
def pantsStarActualComplementLabels {g n k : ℕ} (o : PantsStarOrbit T g n k)
    (hn : 2*k ≤ n) :
    Fin (n-k) ≃ Fin ((T.cut o.val).boundaryCount ((pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k+1)))) :=
  (pantsStarRootLengthIndexEquiv g n k (pantsOrbitLabel T o) hn).trans
    ((pantsOrbitLabelIso T o).boundaryIndexEquiv (0 : Fin (k+1)))

/-- Boundary equivalence expressed at an actual refinement's parent. -/
def pantsStarRelativeComplementLabels {g n k : ℕ} (o : PantsStarOrbit T g n k)
    (hn : 2*k ≤ n) (c : Fin (T.cut o.val).components)
    (hc : c = (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k+1))) :
    Fin (n-k) ≃ Fin ((T.cut o.val).boundaryCount c) :=
  (pantsStarActualComplementLabels T o hn).trans (finCongr (congrArg (T.cut o.val).boundaryCount hc.symm))

theorem pantsStarRelativeComplementLabels_lengths {g n k : ℕ} (o : PantsStarOrbit T g n k)
    (hn : 2*k ≤ n) (c : Fin (T.cut o.val).components)
    (hc : c = (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k+1))) (s : Fin k → ℝ) :
    (T.cut o.val).boundaryLengths s c ∘ pantsStarRelativeComplementLabels T o hn c hc =
      activeBoundaryLengths (show k ≤ n-k by omega) s := by
  subst c
  let I := pantsOrbitLabelIso T o
  let z₀ := pantsStarRootLengthIndexEquiv g n k (pantsOrbitLabel T o) hn
  let z₁ := I.boundaryIndexEquiv (0 : Fin (k+1))
  change ((T.cut o.val).boundaryLengths s (I.vertexEquiv (0 : Fin (k+1))) ∘ z₁) ∘ z₀ = _
  rw [show (T.cut o.val).boundaryLengths s (I.vertexEquiv (0 : Fin (k+1))) ∘ z₁ = _ from
    I.boundaryLengths_reindex s _,pantsStar_root_lengths g n k (pantsOrbitLabel T o) hn]

/-- Fixed-boundary volume ratio for the actual marked star. Its retained
old lengths are the original tuple lengths and the denominator has genus
`g` and `n-k` ends. The relative orbit keeps the specified old label. -/
theorem actual_pants_star_refined_complement_canonical_orbit {g n k m : ℕ}
    (hg : 2 ≤ g) (hn : 2*k ≤ n) (E₀ : PantsStarOrbit T g n k) (D₀ : T.Orbit g n (k+m))
    {ι : Fin k ↪ Fin (k+m)} (R : (T.cut D₀).Gluing ι (T.cut E₀.val))
    (v : Fin (T.cut D₀).components)
    (hRoot : R.vertexMap v = (pantsOrbitLabelIso T E₀).vertexEquiv (0 : Fin (k+1)))
    (hEuler : complexity ((T.cut D₀).genus v) ((T.cut D₀).boundaryCount v) ≤ 1)
    (j : Fin k) (b : Fin 2) (hRetained : (T.cut D₀).edgeVertex (ι j,b) = v)
    (hNew : ∀ e ∉ range ι, ∃ b : Fin 2, (T.cut D₀).edgeVertex (e,b) = v) :
    let c := R.vertexMap v
    let ν := Fintype.card (RefinedComponent.Edge R c)
    let hr : k ≤ n-k := by omega
    let Z := pantsStarRelativeComplementLabels T E₀ hn c hRoot
    ν = m ∧ ∃ o : T.Orbit g (n-k) ν,
      Nonempty ((reindexRelativeEnds (RefinedComponent.descriptor R c) Z).Isomorphism (T.cut o)) ∧
      (Nonempty (NumericBadRoot (T.cut o) 1) ∨ cutOrbitHasFixedOldLeaf T o
        ⟨fun _ : Fin 1 => Fin.castLE hr j,fun i l _ => Subsingleton.elim i l⟩) ∧
      ∀ y : Fin (k+m) → ℝ, (∀ i, 0 ≤ y i) →
        (T.cut D₀).volumeProduct G y / (T.cut E₀.val).volumeProduct G (y ∘ ι) =
          (∏ a, wpVolume G ((T.cut o).genus a) ((T.cut o).boundaryCount a)
            (markedLengths (T.cut o) (activeBoundaryLengths hr (y ∘ ι))
              (RefinedComponent.newLength R c y) a)) /
          wpVolume G g (n-k) (activeBoundaryLengths hr (y ∘ ι)) := by
  dsimp only
  let E := T.cut E₀.val
  let c := R.vertexMap v
  let I := pantsOrbitLabelIso T E₀
  let f := pantsOrbitLabel T E₀
  let hr : k ≤ n-k := by omega
  have hGenus : E.genus c = g := calc
    _ = E.genus (I.vertexEquiv (0 : Fin (k+1))) := congrArg E.genus hRoot
    _ = _ := (I.genus_eq (0 : Fin (k+1))).trans (by simp [pantsCutGraph])
  let Z := pantsStarRelativeComplementLabels T E₀ hn c hRoot
  have hZ (s : Fin k → ℝ) := pantsStarRelativeComplementLabels_lengths T E₀ hn c hRoot s
  obtain ⟨hN,o,hIso,hMarker,hVolume⟩ := actual_refined_complement_canonical_conditional_orbit T
    R v (T.cut_stable D₀) hg hGenus hEuler j b hRetained hNew hr Z hZ
  refine ⟨hN,o,hIso,hMarker,fun y hy => ?_⟩
  have hLeaf (a : Fin E.components) (ha : a ≠ c) : ∃ i,PantsLeafData E i a := by
    let d := I.vertexEquiv.symm a
    have hd : I.vertexEquiv d = a := I.vertexEquiv.apply_symm_apply a
    obtain ⟨i,hi⟩ : ∃ i : Fin k, i.succ = d := by
      refine ⟨d.pred ?_,Fin.succ_pred _ _⟩
      exact fun h => ha (hd.symm.trans ((congrArg I.vertexEquiv h).trans hRoot.symm))
    have hA : I.vertexEquiv i.succ = a := (congrArg I.vertexEquiv hi).trans hd
    have hP := pantsStar_leafData g n k f i
    have hSet : I.vertices {i.succ} = {a} := by simp [MulticurveCutData.Isomorphism.vertices,hA]
    refine ⟨i,⟨?_,?_,?_,?_⟩⟩
    · rw [←hA,I.genus_eq]
      exact hP.genus_zero
    · rw [←hSet,I.cuspSet_vertices]
      exact hP.two_cusps
    · rw [←hSet,I.internalEdges_vertices]
      exact hP.no_internal
    · rw [←hSet,I.crossingEdges_vertices]
      exact hP.crossing
  let s : Fin k → ℝ := y ∘ ι
  have hS : ∀ i, 0 ≤ s i := fun i => hy (ι i)
  have hDenom : wpVolume G (E.genus c) (E.boundaryCount c) (E.boundaryLengths s c) =
      wpVolume G g (n-k) (activeBoundaryLengths hr s) := by
    rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (T.cut_stable E₀.val c)
      (E.boundaryLengths_nonneg s hS c), WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _
      (by unfold Stable; omega) (activeBoundaryLengths_nonneg hr s hS), ←hZ s]
    calc
      _ = boundaryVolumeModel P g (E.boundaryCount c) (E.boundaryLengths s c) :=
        congrArg (fun a => boundaryVolumeModel P a (E.boundaryCount c) (E.boundaryLengths s c)) hGenus
      _ = _ := (boundaryVolumeModel_reindex P _ _ _ _ Z).symm
  rw [RefinedComponent.augmented_volume_ratio_eq_refined_complement R G c hLeaf
    (T.cut_stable D₀) y hy,hDenom,hVolume y hy]

end WP.V5.Critical.DisjointPants
