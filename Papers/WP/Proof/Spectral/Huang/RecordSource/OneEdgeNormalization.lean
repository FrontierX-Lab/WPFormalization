import Papers.WP.Proof.RandomGeometry.PrimitiveNonseparatingCuts
import Papers.WP.Proof.RandomGeometry.SphereOneEdgeCatalogue.Pairing
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry

/-! Full-orbifold normalization of the actual one-edge cuts in (J.14). -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.SimpleOneEdge

open WP WP.External WP.RandomGeometry Finset
open scoped ENNReal

open scoped Classical in
private def nonseparatingCut (g n : ℕ) : MulticurveCutData n 1 where
  components := 1
  genus := fun _ => g-1
  cuspVertex := fun _ => 0
  edgeVertex := fun _ => 0

set_option maxHeartbeats 0 in
-- The proof identifies the nonseparating cut with its original WP volume formula.
open scoped Classical in
/-- The one connected cut occurs exactly once, and its oriented-index factor
is one half on the full-orbifold WP convention. -/
theorem actual_nonseparating_one_edge_normalization_stable {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) (g n : ℕ) (hg : 1 ≤ g) (hst : Stable g n) :
    ∃! o : T.Orbit g n 1,
      (T.cut o).components = 1 ∧ T.coefficient o = (2 : ℝ≥0∞)⁻¹ ∧
      ∀ x : ℝ, 0 ≤ x → (T.cut o).volumeProduct G (fun _ => x) =
        wpVolume G (g-1) (n + 2) (Fin.append (fun _ => 0) (fun _ : Fin 2 => x)) := by
  let D := nonseparatingCut g n
  have hD : D.components = 1 := rfl
  let c : Fin D.components := ⟨0, by omega⟩
  have hChild : Stable (g - 1) (n + 2) := by
    unfold Stable at hst ⊢
    omega
  have hStable (a : Fin D.components) : Stable (D.genus a) (D.boundaryCount a) := by
    rw [OneEdgeCut.one_component_boundaryCount D hD]
    exact hChild
  have hConnected : D.ConnectedWithin univ := by
    refine ⟨⟨c, mem_univ c⟩, ?_⟩
    intro a _ b _
    rw [OneEdgeCut.vertex_eq D hD a b]
  have hEuler : (∑ a, D.genus a) + 1 + 1 = g + D.components := by
    rw [OneEdgeCut.sum_one_component D hD c]
    change g-1 + 1 + 1 = g + 1
    omega
  obtain ⟨o, ⟨I⟩⟩ := T.cut_realizes D hStable hConnected hEuler
  have hO : (T.cut o).components = 1 := by
    have h := Fintype.card_congr I.vertexEquiv
    simpa only [Fintype.card_fin, hD] using h.symm
  have hIndex : D.orientationStabilizerIndex = 2 := by
    have hFlip (b : Fin 1 → Bool) : D.FlipPreserves b := by
      refine ⟨Equiv.refl _, (fun _ => rfl), (fun _ => rfl), (fun _ _ => rfl)⟩
    have E : {b : Fin 1 → Bool // D.FlipPreserves b} ≃ Bool :=
      { toFun := fun b => b.val 0
        invFun := fun b => ⟨fun _ => b, hFlip _⟩
        left_inv := fun b => Subtype.ext (funext fun i => by rw [Fin.eq_zero i])
        right_inv := fun _ => rfl }
    unfold MulticurveCutData.orientationStabilizerIndex
    rw [Nat.card_congr E, Nat.card_eq_fintype_card]
    rfl
  refine ⟨o, ⟨hO, ?_, ?_⟩, ?_⟩
  · unfold MulticurveTopology.coefficient
    rw [← I.orientationStabilizerIndex_eq, hIndex]
    rfl
  · intro x hx
    rw [← I.volumeProduct_eq G (fun _ => x) (fun _ => hx) hStable]
    unfold MulticurveCutData.volumeProduct
    rw [OneEdgeCut.prod_one_component D hD c]
    let Ec : {i : Fin n // D.cuspVertex i = c} ≃ Fin n :=
      { toFun := Subtype.val
        invFun := fun i => ⟨i, OneEdgeCut.vertex_eq D hD _ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let Ee : {ij : Fin 1 × Fin 2 // D.edgeVertex ij = c} ≃ Fin 2 :=
      { toFun := fun ij => ij.val.2
        invFun := fun j => ⟨(0, j), OneEdgeCut.vertex_eq D hD _ _⟩
        left_inv := fun ij => Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
        right_inv := fun _ => rfl }
    let e : Fin (D.boundaryCount c) ≃ Fin (n + 2) :=
      (Fintype.equivFin (D.Boundary c)).symm.trans ((Ec.sumCongr Ee).trans (finSumFinEquiv : _))
    let y : Fin (n + 2) → ℝ := Fin.append (fun _ : Fin n => 0) (fun _ : Fin 2 => x)
    have hLen (i : Fin (D.boundaryCount c)) : D.boundaryLengths (fun _ => x) c i = y (e i) := by
      have hh : e i = finSumFinEquiv
        ((Ec.sumCongr Ee) ((Fintype.equivFin (D.Boundary c)).symm i)) := rfl
      rw [hh]
      unfold MulticurveCutData.boundaryLengths
      cases hb : (Fintype.equivFin (D.Boundary c)).symm i with
      | inl j => simp [y, Ec, Ee, finSumFinEquiv]
      | inr j => simp [y, Ec, Ee, finSumFinEquiv]
    have hEq : D.boundaryLengths (fun _ => x) c = y ∘ e := funext hLen
    have hY (i : Fin (n + 2)) : 0 ≤ y i := by
      refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [y, hx]
    rw [OneEdgeCut.one_component_genus D hD hEuler c,
      WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (by
        simpa only [OneEdgeCut.one_component_genus D hD hEuler c] using hStable c)
        (D.boundaryLengths_nonneg _ (fun _ => hx) c),
      WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hChild hY, hEq]
    exact boundaryVolumeModel_reindex P (g-1) _ _ y e
  · intro p hp
    exact T.cut_classifies p o (OneEdgeCut.one_component_isomorphism (T.cut p)
      hp.1 hO (T.cut_euler p) (T.cut_euler o))

open scoped Classical in
theorem actual_nonseparating_one_edge_normalization {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) (g n : ℕ) (hg : 3 ≤ g) :
    ∃! o : T.Orbit g n 1,
      (T.cut o).components = 1 ∧ T.coefficient o = (2 : ℝ≥0∞)⁻¹ ∧
      ∀ x : ℝ, 0 ≤ x → (T.cut o).volumeProduct G (fun _ => x) =
        wpVolume G (g - 1) (n + 2) (Fin.append (fun _ => 0) (fun _ : Fin 2 => x)) :=
  actual_nonseparating_one_edge_normalization_stable T g n (by omega) (by unfold Stable; omega)

end WP.V5.Spectral.SimpleOneEdge
