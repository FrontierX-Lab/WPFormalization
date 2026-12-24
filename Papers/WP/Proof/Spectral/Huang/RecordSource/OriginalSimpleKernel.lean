import Papers.WP.Proof.Spectral.Huang.RecordSource.SeparatingOneEdgeWeight

/-! The original simple-cut WP kernel, with all labelled allocations. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.SimpleOneEdge

open WP WP.External WP.RandomGeometry WP.V5.Stage1.SphereEdge Finset
open scoped ENNReal

set_option maxHeartbeats 0 in
-- The proof compares the original separating and nonseparating slice volumes.
open scoped Classical in
private theorem separated_component_volume {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    {n : ℕ} (D : MulticurveCutData n 1) (hc : D.ConnectedWithin univ) (hd : D.components = 2)
    (c : Fin D.components) (hStable : Stable (D.genus c) (D.boundaryCount c)) (x : ℝ) (hx : 0 ≤ x) :
    let m := Fintype.card {i : Fin n // D.cuspVertex i = c}
    wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths (fun _ => x) c) =
      wpVolume G (D.genus c) (m + 1) (Fin.append (fun _ : Fin m => 0) (fun _ : Fin 1 => x)) := by
  let C := {i : Fin n // D.cuspVertex i = c}
  let m := Fintype.card C
  let Q := {ij : Fin 1 × Fin 2 // D.edgeVertex ij = c}
  have hCard := one_edge_boundaryCount D hc hd c
  have hC (i j : Q) : i = j := Subtype.ext
    (OneEdgeCut.edgeVertex_injective D hc hd (i.property.trans j.property.symm))
  obtain ⟨ij, hij⟩ := WP.Critical.CutGraphData.edgeVertex_surjective D (by norm_num) hc c
  let eqEdge : Q ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨ij, hij⟩
      left_inv := fun i => hC _ i
      right_inv := fun _ => Subsingleton.elim _ _ }
  let e : Fin (D.boundaryCount c) ≃ Fin (m + 1) :=
    (Fintype.equivFin (D.Boundary c)).symm.trans
      (((Fintype.equivFin C).sumCongr eqEdge).trans (finSumFinEquiv : _))
  let y : Fin (m + 1) → ℝ := Fin.append (fun _ : Fin m => 0) (fun _ : Fin 1 => x)
  have hLen (i : Fin (D.boundaryCount c)) : D.boundaryLengths (fun _ => x) c i = y (e i) := by
    have hh : e i = finSumFinEquiv (((Fintype.equivFin C).sumCongr eqEdge)
        ((Fintype.equivFin (D.Boundary c)).symm i)) := rfl
    rw [hh]
    unfold MulticurveCutData.boundaryLengths
    cases (Fintype.equivFin (D.Boundary c)).symm i with
    | inl j => simp [y, eqEdge, finSumFinEquiv]
    | inr j =>
      change x = y (Fin.natAdd m (0 : Fin 1))
      exact (Fin.append_right (fun _ : Fin m => (0 : ℝ)) (fun _ : Fin 1 => x) 0).symm
  have hY (i : Fin (m + 1)) : 0 ≤ y i := by
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [y, hx]
  have hs : Stable (D.genus c) (m + 1) := by rwa [hCard] at hStable
  have hReindex : D.boundaryLengths (fun _ => x) c = y ∘ e := funext hLen
  change wpVolume G (D.genus c) (D.boundaryCount c) _ = wpVolume G (D.genus c) (m + 1) y
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hStable
    (D.boundaryLengths_nonneg _ (fun _ => hx) c),
    WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hs hY, hReindex]
  exact boundaryVolumeModel_reindex P (D.genus c) _ _ y e

open scoped Classical in
private theorem ordered_cut_actual_volume {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    {g n : ℕ} (q : OrderedSeparatingCut g n) (x : ℝ) (hx : 0 ≤ x) :
    q.cut.volumeProduct G (fun _ => x) =
      wpVolume G q.val.1 (q.val.2.card + 1)
          (Fin.append (fun _ => 0) (fun _ : Fin 1 => x)) *
        wpVolume G (g-q.val.1) (n-q.val.2.card + 1)
          (Fin.append (fun _ => 0) (fun _ : Fin 1 => x)) := by
  unfold MulticurveCutData.volumeProduct
  have h0 := separated_component_volume G q.cut q.connected q.components 0 (q.stable 0) x hx
  have h1 := separated_component_volume G q.cut q.connected q.components 1 (q.stable 1) x hx
  have hC0 : Fintype.card {i : Fin n // q.cut.cuspVertex i = 0} = q.val.2.card
    := capCut_cusps_zero q.val.2
  have hC1 : Fintype.card {i : Fin n // q.cut.cuspVertex i = 1} = n-q.val.2.card := by
    rw [show Fintype.card {i : Fin n // q.cut.cuspVertex i = 1} = (univ \ q.val.2).card from
      capCut_cusps_one q.val.2, Finset.card_sdiff_of_subset (Finset.subset_univ q.val.2)]
    simp
  dsimp only at h0 h1
  rw [hC0] at h0
  rw [hC1] at h1
  change (∏ c : Fin 2, wpVolume G (q.cut.genus c) (q.cut.boundaryCount c) _) = _
  rw [Fin.prod_univ_two, h0, h1]
  rfl

open scoped Classical in
private def orderedAllocation {g n : ℕ} (q : OrderedSeparatingCut g n)
  : SeparatingAllocation g n := by
  have hC : q.val.2.card ≤ n := by simpa only [Fintype.card_fin] using q.val.2.card_le_univ
  refine ⟨(q.val.1, ⟨q.val.2.card, Nat.lt_succ_of_le hC⟩), ?_, ?_⟩
  · exact q.property.1
  · have h := q.property.2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ q.val.2), card_univ, Fintype.card_fin] at h
    exact h

set_option maxHeartbeats 0 in
-- The proof compares the original separating and nonseparating slice volumes.
open scoped Classical in
private lemma ordered_allocation_card {g n : ℕ} (a : SeparatingAllocation g n) :
    (univ.filter (fun q : OrderedSeparatingCut g n => orderedAllocation q = a)).card
      = n.choose a.val.2 := by
  let sel := (univ : Finset (Fin n)).powersetCard a.val.2.val
  have hSel (S : Finset (Fin n)) : S ∈ sel ↔ S.card = a.val.2.val := by
    simp [sel]
  let fromSel (S : sel) : OrderedSeparatingCut g n :=
    ⟨(a.val.1, S.val), by
      have h := a.property.1
      rw [(hSel S.val).mp S.property]
      exact h, by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S.val), card_univ, Fintype.card_fin,
        (hSel S.val).mp S.property]
      exact a.property.2⟩
  have hef (S : sel) : orderedAllocation (fromSel S) = a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Fin.ext ((hSel S.val).mp S.property)
  let dom := univ.filter (fun q : OrderedSeparatingCut g n => orderedAllocation q = a)
  have hDom (q : dom) : orderedAllocation q.val = a := (mem_filter.mp q.property).2
  let e : dom ≃ sel :=
    { toFun := fun q => ⟨q.val.val.2, (hSel q.val.val.2).mpr
        (congrArg (fun z : SeparatingAllocation g n => z.val.2.val) (hDom q))⟩
      invFun := fun S => ⟨fromSel S, mem_filter.mpr ⟨mem_univ _, hef S⟩⟩
      left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext
        (congrArg (fun z : SeparatingAllocation g n => z.val.1) (hDom q)).symm rfl))
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  simp only [Fintype.card_coe, Finset.card_powersetCard, card_univ, Fintype.card_fin, sel] at h
  exact h

open scoped Classical in
private def separatingVolumeProduct {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    {g n : ℕ} (a : SeparatingAllocation g n) (x : ℝ) : ℝ :=
    wpVolume G a.val.1 (a.val.2 + 1) (Fin.append (fun _ => 0) (fun _ : Fin 1 => x))*
      wpVolume G (g-a.val.1) (n-a.val.2 + 1) (Fin.append (fun _ => 0) (fun _ : Fin 1 => x))

open scoped Classical in
private theorem ordered_separating_volume_sum {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (g n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ q : OrderedSeparatingCut g n, q.cut.volumeProduct G (fun _ => x)) =
      ∑ a : SeparatingAllocation g n, (n.choose a.val.2 : ℝ) * separatingVolumeProduct G a x := by
  have hV (q : OrderedSeparatingCut g n) : q.cut.volumeProduct G (fun _ => x)
    = separatingVolumeProduct G (orderedAllocation q) x := by
    exact ordered_cut_actual_volume G q x hx
  simp_rw [hV]
  calc
    _ = ∑ a : SeparatingAllocation g n,
        ∑ q ∈ univ.filter (fun q : OrderedSeparatingCut g n => orderedAllocation q = a),
          separatingVolumeProduct G (orderedAllocation q) x := by
      symm
      rw [sum_fiberwise_eq_sum_filter]
      simp
    _ = _ := by
      apply sum_congr rfl
      intro a _
      have he : (∑ q ∈ univ.filter (fun q : OrderedSeparatingCut g n => orderedAllocation q = a),
        separatingVolumeProduct G (orderedAllocation q) x) =
          (∑ _q ∈ univ.filter (fun q : OrderedSeparatingCut g n => orderedAllocation q = a),
            separatingVolumeProduct G a x) :=
        sum_congr rfl (fun q hq => congrArg (fun b => separatingVolumeProduct G b x)
          (mem_filter.mp hq).2)
      rw [he, sum_const, nsmul_eq_mul, ordered_allocation_card]

set_option maxHeartbeats 0 in
-- The proof compares the original separating and nonseparating slice volumes.
open scoped Classical in
/-- Summing actual separating volumes before normalization gives exactly
one half of the source oriented ordered kernel. Combined with the unique
nonseparating coefficient it determines the density in (J.14). -/
theorem actual_simple_one_edge_kernel_stable {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) (g n : ℕ) (hg : 1 ≤ g) (hst : Stable g n)
    (x : ℝ) (hx : 0 ≤ x) :
    (∑ o : T.Orbit g n 1, (T.coefficient o).toReal *
      (T.cut o).volumeProduct G (fun _ => x)) / cuspVolume G g n =
      (1 / 2 : ℝ) * (huangNonseparatingKernel G g n x + orderedSeparatingTail G g n 0 x) := by
  let f (o : T.Orbit g n 1) := (T.coefficient o).toReal * (T.cut o).volumeProduct G (fun _ => x)
  have hSplit : ∑ o, f o = (∑ o : PrimitiveNonseparatingOrbit T g n, f o.val) +
      (∑ o : SeparatingOneEdgeOrbit T g n, f o.val) := by
    have h (o : T.Orbit g n 1) : ¬((T.cut o).components = 1) ↔ (T.cut o).components = 2 :=
      (OneEdgeCut.components_one_or_two (T.cut o) (T.cut_connected o)).elim
        (fun h => by simp [h]) (fun h => by simp [h])
    let e : {o : T.Orbit g n 1 // ¬(T.cut o).components = 1} ≃ SeparatingOneEdgeOrbit T g n :=
      Equiv.subtypeEquivRight h
    rw [← Equiv.sum_comp e (fun o => f o.val)]
    exact (Fintype.sum_subtype_add_sum_subtype
      (fun o : T.Orbit g n 1 => (T.cut o).components = 1) f).symm
  let U := wpVolume G (g-1) (n + 2) (Fin.append (fun _ => 0) (fun _ : Fin 2 => x))
  have hNon : (∑ o : PrimitiveNonseparatingOrbit T g n, f o.val) = (1 / 2 : ℝ) * U := by
    obtain ⟨o, ho, _⟩ := actual_nonseparating_one_edge_normalization_stable T g n hg hst
    let e : PrimitiveNonseparatingOrbit T g n := ⟨o, ho.1⟩
    have hSingle : (univ : Finset (PrimitiveNonseparatingOrbit T g n)) = {e} := by
      ext q
      have h := (primitiveNonseparatingOrbit_subsingleton T g n).elim q e
      simp [h]
    rw [hSingle, sum_singleton]
    change (T.coefficient o).toReal * (T.cut o).volumeProduct G (fun _ => x) = _
    rw [ho.2.1, ho.2.2 x hx]
    simp [U, div_eq_mul_inv]
  have hsep : (∑ o : SeparatingOneEdgeOrbit T g n, f o.val) =
      (1 / 2 : ℝ) * (∑ a
        : SeparatingAllocation g n, (n.choose a.val.2 : ℝ) * separatingVolumeProduct G a x) := by
    rw [← ordered_separating_volume_sum G g n x hx]
    exact separating_one_edge_kernel_eq_half_ordered T x hx
  rw [hSplit, hNon, hsep]
  unfold huangNonseparatingKernel orderedSeparatingTail separatingWeight
  simp only [Nat.zero_le, ite_true, ←sum_div]
  change ((1 / 2 : ℝ) * U + (1 / 2 : ℝ) * (∑ a
    : SeparatingAllocation g n, (n.choose a.val.2 : ℝ) * separatingVolumeProduct G a x))/
    cuspVolume G g n = _
  unfold separatingVolumeProduct
  ring

open scoped Classical in
theorem actual_simple_one_edge_kernel {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) (g n : ℕ) (hg : 3 ≤ g) (x : ℝ) (hx : 0 ≤ x) :
    (∑ o : T.Orbit g n 1, (T.coefficient o).toReal *
      (T.cut o).volumeProduct G (fun _ => x)) / cuspVolume G g n =
      (1 / 2 : ℝ) * (huangNonseparatingKernel G g n x + orderedSeparatingTail G g n 0 x) :=
  actual_simple_one_edge_kernel_stable T g n (by omega) (by unfold Stable; omega) x hx

open scoped Classical in
/-- On a punctured sphere the actual one-edge kernel has only the separating
contribution. This gives the genus-zero case of the stable-signature law. -/
theorem actual_sphere_simple_one_edge_kernel {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ o : T.Orbit 0 n 1, (T.coefficient o).toReal *
      (T.cut o).volumeProduct G (fun _ => x)) / cuspVolume G 0 n =
      (1 / 2 : ℝ) * orderedSeparatingTail G 0 n 0 x := by
  let e : T.Orbit 0 n 1 ≃ SeparatingOneEdgeOrbit T 0 n :=
    Equiv.subtypeUnivEquiv (fun o => (sphere_one_edge_genera (T.cut o)
      (T.cut_connected o) (T.cut_euler o)).1) |>.symm
  let F (o : T.Orbit 0 n 1) := (T.coefficient o).toReal * (T.cut o).volumeProduct G (fun _ => x)
  have hs : (∑ o, F o) = ∑ o : SeparatingOneEdgeOrbit T 0 n, F o.val :=
    (Equiv.sum_comp e.symm F).symm
  change (∑ o, F o) / cuspVolume G 0 n = _
  rw [hs, separating_one_edge_kernel_eq_half_ordered T x hx,
    ordered_separating_volume_sum G 0 n x hx]
  unfold orderedSeparatingTail separatingWeight separatingVolumeProduct
  simp only [Nat.zero_le, ite_true, ← sum_div]
  ring

end WP.V5.Spectral.SimpleOneEdge
