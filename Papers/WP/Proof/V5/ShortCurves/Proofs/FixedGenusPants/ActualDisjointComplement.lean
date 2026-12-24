import Papers.WP.Proof.External.MulticurveCutIsomorphism
import Papers.WP.Proof.RandomGeometry.PantsCutTopology
import Papers.WP.Proof.RandomGeometry.PantsCutIsomorphism
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsStarBoundary
import Papers.WP.Proof.Spectral.Supercritical.OriginalBranchArea.Dictionary

/-! The common actual cut of a short pants tuple, with its original cusp
labels and the topological type of the physical complement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z

namespace WP.V5.Stage1.HTMoments

open Set Function WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.RandomGeometry WP.V5.Stage1.SourceBranchArea

/-- Distinct sufficiently short two-cusp pants have disjoint physical
waists, interiors and cusp pairs. Cutting all the waists leaves exactly
the pants and one connected original complement of volume type `(g,n-r)`.
The complement has `n-2r` original cusps and `r` geodesic boundary slots. -/
theorem original_short_pants_actual_disjoint_and_complement
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{u,v,w,z} G H) (C : CollarGeometry G H T)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n r : ℕ} (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin r → H.Primitive g n X) (hκ : Function.Injective κ)
    (L : ℝ) (hL : L < 2 * Real.arsinh 1) (hlen : ∀ i, H.length (κ i) ≤ L)
    (S : Fin r → Finset (Fin n)) (hS : ∀ i, H.planarSide (κ i) = some (S i))
    (hCard : ∀ i, (S i).card = 2) :
    ∃ (o : T.Orbit g n r) (ho : T.orbitMem o X κ)
      (leaf : Fin r → Fin (T.cut o).components) (root : Fin (T.cut o).components),
      let R := Cuts.cut o X κ ho
      let B := A.model g n X
      Pairwise (Disjoint on fun i => B.curves.trace (A.primitiveEquiv g n X (κ i))) ∧
      Pairwise (Disjoint on fun i => (R.piece (leaf i)).point '' intrinsicInterior (R.piece (leaf i)).model) ∧
      Pairwise (Disjoint on S) ∧
      (∀ i, (T.cut o).cuspSet {leaf i} = S i) ∧
      (∀ i, let Y := R.piece (leaf i)
        Y.model.genus = 0 ∧ Y.model.cusps = 2 ∧ Y.model.boundaries = 1 ∧
        ∀ j, Y.primitiveProjection (Y.boundary.curve j) = A.primitiveEquiv g n X (κ i)) ∧
      root ∉ range leaf ∧ (∀ c, c = root ∨ c ∈ range leaf) ∧
      (R.piece root).model.genus = g ∧
      (R.piece root).model.cusps = n - 2 * r ∧ (R.piece root).model.boundaries = r ∧
      (R.piece root).model.cusps + (R.piece root).model.boundaries = n - r := by
  classical
  by_cases hr₀ : r = 0
  · subst r
    obtain ⟨o,ho,_⟩ := T.orbit_partition X κ hκ (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
    let D := T.cut o
    let R := Cuts.cut o X κ ho
    obtain ⟨root, _⟩ := (T.cut_connected o).1
    have hOnlyRoot (v : Fin D.components) : v = root := by
      have hPath := (T.cut_connected o).2 root (Finset.mem_univ _) v (Finset.mem_univ _)
      induction hPath with
      | refl => rfl
      | tail _ h _ =>
          obtain ⟨_,_,e,_⟩ := h
          exact Fin.elim0 e
    let : Unique (Fin D.components) := ⟨⟨root⟩, hOnlyRoot⟩
    have hComponents : D.components = 1 := by
      have h : Fintype.card (Fin D.components) = 1 := Fintype.card_unique
      simpa only [Fintype.card_fin] using h
    have hGenus : D.genus root = g := by
      have h := T.cut_euler o
      change (∑ c, D.genus c) + 0 + 1 = g + D.components at h
      rw [Fintype.sum_unique] at h
      change D.genus root + 0 + 1 = g + D.components at h
      omega
    let eCusp : {j : Fin n // D.cuspVertex j = root} ≃ Fin n :=
      ⟨Subtype.val, fun j => ⟨j,hOnlyRoot _⟩, fun _ => rfl, fun _ => rfl⟩
    have hCusp : (R.piece root).model.cusps = n := by
      simpa only [Fintype.card_fin] using Fintype.card_congr ((R.cuspEquiv root).trans eCusp)
    let : IsEmpty {p : Fin 0 × Fin 2 // D.edgeVertex p = root} :=
      ⟨fun p => Fin.elim0 p.val.1⟩
    have hBoundary : (R.piece root).model.boundaries = 0 := by
      simpa only [Fintype.card_fin, Fintype.card_of_isEmpty] using Fintype.card_congr (R.halfSideEquiv root)
    refine ⟨o,ho,Fin.elim0,root,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,
      fun v => Or.inl (hOnlyRoot v),(R.genus_eq root).trans hGenus,?_,hBoundary,?_⟩
    · rintro ⟨i,_⟩
      exact Fin.elim0 i
    · simpa only [Nat.mul_zero, Nat.sub_zero] using hCusp
    · change (R.piece root).model.cusps + (R.piece root).model.boundaries = n - 0
      rw [hCusp, hBoundary, Nat.add_zero, Nat.sub_zero]
  have hr : 0 < r := Nat.pos_of_ne_zero hr₀
  obtain ⟨o, ho, leaf, hleaf, hLabels⟩ :=
    short_pants_tuple_cut T C hg L hL X κ hκ hlen S hS hCard
  let D := T.cut o
  let R := Cuts.cut o X κ ho
  let f := pantsCutLabels D leaf hleaf
  let I : (pantsCutGraph g n r f).Isomorphism D :=
    pantsCutStarIso D leaf hleaf (T.cut_connected o) ⟨0,hr⟩ g (T.cut_euler o)
  let root := I.vertexEquiv (0 : Fin (r+1))
  have hLeaf (i : Fin r) : I.vertexEquiv i.succ = leaf i :=
    pantsStarVertexEquiv_succ D leaf hleaf (T.cut_connected o) ⟨0,hr⟩ i
  have hN : 2 * r ≤ n := by
    have h := Fintype.card_le_of_injective f.val f.val.injective
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm] using h
  let eCusp : {j : Fin n // (pantsCutGraph g n r f).cuspVertex j = (0 : Fin (r+1))} ≃
      {j : Fin n // D.cuspVertex j = root} :=
    (Equiv.refl (Fin n)).subtypeEquiv (fun j => by
      change _ ↔ D.cuspVertex j = I.vertexEquiv (0 : Fin (r+1))
      rw [← I.cusp_eq j, I.vertexEquiv.injective.eq_iff])
  have hRootCusp := Nat.card_congr ((R.cuspEquiv root).trans eCusp.symm)
  rw [Nat.card_fin, pantsStar_root_cusp_card] at hRootCusp
  have hRootEnds := (original_boundaryCount_eq_model A T o X κ ho R root).symm.trans
    ((I.boundaryCount_eq (0 : Fin (r+1))).symm.trans (pantsStar_root_boundaryCount g n r f hN))
  have hRootBoundary : (R.piece root).model.boundaries = r := by
    rw [hRootCusp] at hRootEnds
    omega
  refine ⟨o, ho, leaf, root, ?_, ?_, ?_, hLabels, ?_, ?_, ?_, ?_, hRootCusp, hRootBoundary, hRootEnds⟩
  · intro i j hij
    exact (AC.disjoint_iff g n X (κ i) (κ j) (hκ.ne hij)).mp
      (C.shortSimple_disjoint _ _ (hκ.ne hij) (H.planar_simple _ _ (hS i))
        (H.planar_simple _ _ (hS j)) ((hlen i).trans_lt hL) ((hlen j).trans_lt hL))
  · intro i j hij
    change Disjoint ((R.piece (leaf i)).point '' intrinsicInterior (R.piece (leaf i)).model)
      ((R.piece (leaf j)).point '' intrinsicInterior (R.piece (leaf j)).model)
    rw [R.image_eq, R.image_eq, Set.disjoint_left]
    rintro p ⟨_, hi⟩ ⟨_, hj⟩
    exact (pantsLeaf_injective D leaf hleaf).ne hij (hi.symm.trans hj)
  · intro i j hij
    change Disjoint (S i) (S j)
    rw [← hLabels i, ← hLabels j]
    exact pants_leaf_cusp_disjoint D leaf hleaf i j hij
  · intro i
    have hCusp : (R.piece (leaf i)).model.cusps = 2 := by
      let e := Equiv.subtypeEquivRight (fun j : Fin n => show
        D.cuspVertex j = leaf i ↔ j ∈ D.cuspSet {leaf i} by simp [MulticurveCutData.cuspSet])
      have hcount := Fintype.card_congr ((R.cuspEquiv (leaf i)).trans e)
      simpa [show D.cuspSet {leaf i} = S i from hLabels i, hCard i] using hcount
    have hB := original_boundaryCount_eq_model A T o X κ ho R (leaf i)
    rw [pantsLeaf_boundaryCount D i (leaf i) (hleaf i), hCusp] at hB
    have hBoundary : (R.piece (leaf i)).model.boundaries = 1 := by omega
    refine ⟨(R.genus_eq _).trans (hleaf i).genus_zero, hCusp, hBoundary, ?_⟩
    intro j
    rw [R.boundary_eq (leaf i) j]
    obtain ⟨⟨e,s⟩, h⟩ := R.halfSideEquiv (leaf i) j
    have he : e = i := (pantsLeaf_edge_iff D i (leaf i) (hleaf i) e).mp
      (by fin_cases s
          · exact Or.inl h
          · exact Or.inr h)
    change A.primitiveEquiv g n X (κ e) = A.primitiveEquiv g n X (κ i)
    rw [he]
  · rintro ⟨i, hi⟩
    exact (Fin.succ_ne_zero i) (I.vertexEquiv.injective ((hLeaf i).trans hi))
  · intro c
    obtain ⟨i, rfl⟩ := I.vertexEquiv.surjective c
    exact Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i,(hLeaf i).symm⟩) i
  · exact (R.genus_eq root).trans ((I.genus_eq (0 : Fin (r+1))).trans rfl)

end WP.V5.Stage1.HTMoments
