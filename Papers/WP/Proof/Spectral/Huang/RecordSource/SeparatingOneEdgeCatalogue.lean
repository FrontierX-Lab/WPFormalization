import Papers.WP.Proof.Spectral.Huang.RecordSource.OneEdgeNormalization

/-! The two ordered presentations of a separating one-edge cut, with
precisely the closed equal-genus fixed point. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.SimpleOneEdge

open WP WP.External WP.RandomGeometry WP.V5.Stage1.SphereEdge Finset
open scoped ENNReal

open scoped Classical in
private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

open scoped Classical in
abbrev OrderedSeparatingCut (g n : ℕ) :=
  {q : Fin (g + 1) × Finset (Fin n) //
    Stable q.1 (q.2.card + 1) ∧ Stable (g-q.1) ((univ \ q.2).card + 1)}

namespace OrderedSeparatingCut

variable {g n : ℕ} (q : OrderedSeparatingCut g n)

open scoped Classical in
/-- The original left-genus split and original labelled cusp subset. -/
abbrev cut : MulticurveCutData n 1 :=
  {capCut q.val.2 with genus := Fin.cases q.val.1 (fun _ => g-q.val.1)}

open scoped Classical in
lemma components : q.cut.components = 2 := rfl

open scoped Classical in
lemma connected : q.cut.ConnectedWithin univ := capCut_connected q.val.2

open scoped Classical in
lemma euler : (∑ c, q.cut.genus c) + 1 + 1 = g + q.cut.components := by
  change (∑ c : Fin 2, Fin.cases (q.val.1 : ℕ) (fun _ : Fin 1 => g-q.val.1) c) + 1 + 1 = g + 2
  rw [Fin.sum_univ_two]
  have h := q.val.1.isLt
  change q.val.1.val + (g-q.val.1.val) + 1 + 1 = g + 2
  omega

open scoped Classical in
lemma stable (c : Fin q.cut.components) : Stable (q.cut.genus c) (q.cut.boundaryCount c) := by
  rw [one_edge_boundaryCount q.cut q.connected q.components]
  fin_cases c
  · change Stable q.val.1 (Fintype.card {i : Fin n // (capCut q.val.2).cuspVertex i = 0}+1)
    rw [capCut_cusps_zero]
    exact q.property.1
  · change Stable (g-q.val.1) (Fintype.card {i : Fin n // (capCut q.val.2).cuspVertex i = 1}+1)
    rw [capCut_cusps_one]
    exact q.property.2

open scoped Classical in
/-- The same cut presented with the opposite distinguished side. -/
def flip : OrderedSeparatingCut g n :=
  ⟨(⟨g-q.val.1, by omega⟩, univ \ q.val.2), q.property.2, by
    have h : g-(g-q.val.1) = q.val.1 := by have := q.val.1.isLt; omega
    simpa only [h, complement_twice] using q.property.1⟩

open scoped Classical in
lemma flip_flip : q.flip.flip = q := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    change g-(g-q.val.1) = q.val.1
    have h := q.val.1.isLt
    omega
  · exact complement_twice q.val.2

open scoped Classical in
/-- Both side presentations have the same original cut with its edge reversed. -/
def flipIsomorphism : q.cut.Isomorphism q.flip.cut := by
  refine ⟨Equiv.swap 0 1, (fun _ => true), ?_, ?_, ?_⟩
  · intro c
    change Fin 2 at c
    have h : g-(g-q.val.1) = q.val.1 := by have := q.val.1.isLt; omega
    fin_cases c <;> simp [cut, flip, h] <;> rfl
  · intro i
    by_cases hi : i ∈ q.val.2 <;> simp [cut, flip, capCut, hi]
  · intro _ j
    fin_cases j <;> simp [cut, capCut]

set_option maxHeartbeats 0 in
-- The proof reads the original separating cut and identifies both orientations.
open scoped Classical in
/-- A one-edge isomorphism identifies two ordered data exactly when they
have the same distinguished side or the opposite side. -/
theorem eq_or_flip_of_isomorphism {q p : OrderedSeparatingCut g n}
    (I : q.cut.Isomorphism p.cut) : p = q ∨ p = q.flip := by
  have aux {r : OrderedSeparatingCut g n} (J : q.cut.Isomorphism r.cut)
      (h0 : J.vertexEquiv 0 = 0) : r = q := by
    have h1 : J.vertexEquiv 1 = 1 := by
      have hne := J.vertexEquiv.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
      rw [h0] at hne
      exact (fin_two_cases (J.vertexEquiv 1)).resolve_left hne
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have h := J.genus_eq 0
      rw [h0] at h
      exact h
    · ext i
      have h := J.cusp_eq i
      change J.vertexEquiv (if i ∈ q.val.2 then 0 else 1) =
        (if i ∈ r.val.2 then 0 else 1) at h
      by_cases hq : i ∈ q.val.2 <;> by_cases hr : i ∈ r.val.2 <;> simp_all
  by_cases h0 : I.vertexEquiv 0 = 0
  · exact Or.inl (aux I h0)
  · have h1 : I.vertexEquiv 0 = 1 := by
      exact (fin_two_cases (I.vertexEquiv 0)).resolve_left h0
    have hh : (I.trans p.flipIsomorphism).vertexEquiv 0 = 0 := by
      change Equiv.swap (0 : Fin 2) 1 (I.vertexEquiv 0) = 0
      rw [h1, Equiv.swap_apply_right]
    have he := congrArg OrderedSeparatingCut.flip (aux (I.trans p.flipIsomorphism) hh)
    exact Or.inr (by rwa [p.flip_flip] at he)

set_option maxHeartbeats 0 in
-- The proof reads the original separating cut and identifies both orientations.
open scoped Classical in
/-- Every genuine separating cut has one of the original ordered labelled
presentations. The genus sum and both degrees are verified from the cut. -/
theorem exists_of_cut (D : MulticurveCutData n 1) (hd : D.components = 2)
    (hc : D.ConnectedWithin univ) (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (he : (∑ c, D.genus c) + 1 + 1 = g + D.components) :
    ∃ q : OrderedSeparatingCut g n, Nonempty (D.Isomorphism q.cut) := by
  let e : Fin 1 × Fin 2 ≃ Fin D.components := Equiv.ofBijective D.edgeVertex
    ⟨OneEdgeCut.edgeVertex_injective D hc hd,
      WP.Critical.CutGraphData.edgeVertex_surjective D (by norm_num) hc⟩
  let e₂ : Fin 1 × Fin 2 ≃ Fin 2 :=
    { toFun := Prod.snd
      invFun := fun j => (0, j)
      left_inv := fun a => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
  let E : Fin D.components ≃ Fin 2 := e.symm.trans e₂
  let c0 := D.edgeVertex (0, 0)
  let c1 := D.edgeVertex (0, 1)
  have hE (j : Fin 2) : E (D.edgeVertex (0, j)) = j := by
    have h : e (0, j) = D.edgeVertex (0, j) := rfl
    change e₂ (e.symm (D.edgeVertex (0, j))) = j
    rw [← h, e.symm_apply_apply]
    rfl
  have hGen : D.genus c0 + D.genus c1 = g := by
    have h := Equiv.sum_comp E (D.genus ∘ E.symm)
    have h0 : E.symm 0 = c0 := E.symm_apply_eq.mpr (hE 0).symm
    have h1 : E.symm 1 = c1 := E.symm_apply_eq.mpr (hE 1).symm
    simp only [Function.comp_def, E.symm_apply_apply, Fin.sum_univ_two, h0, h1] at h
    omega
  let S : Finset (Fin n) := univ.filter (fun i => E (D.cuspVertex i) = 0)
  have hCard : Fintype.card {i : Fin n // D.cuspVertex i = c0} = S.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp only [S, mem_filter, mem_univ, true_and]
    rw [← hE 0, E.injective.eq_iff]
  have hCard' : Fintype.card {i : Fin n // D.cuspVertex i = c1} = (univ \ S).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp only [S, mem_sdiff, mem_filter, mem_univ, true_and]
    have hh : D.cuspVertex i = c1 ↔ E (D.cuspVertex i) = 1 := by
      rw [← hE 1, E.injective.eq_iff]
    rw [hh]
    omega
  have hStable₀ := hs c0
  have hStable₁ := hs c1
  rw [one_edge_boundaryCount D hc hd, hCard] at hStable₀
  rw [one_edge_boundaryCount D hc hd, hCard'] at hStable₁
  let q : OrderedSeparatingCut g n :=
    ⟨(⟨D.genus c0, by omega⟩, S), hStable₀, by
      change Stable (g-D.genus c0) ((univ \ S).card + 1)
      rwa [show g-D.genus c0 = D.genus c1 by omega]⟩
  refine ⟨q, ⟨E, (fun _ => false), ?_, ?_, ?_⟩⟩
  · intro i
    rcases OneEdgeCut.vertex_endpoints D hc i with hi|hi
    · rw [hi, hE 0]
      rfl
    · rw [hi, hE 1]
      change g-D.genus c0 = D.genus c1
      omega
  · intro i
    change E (D.cuspVertex i) = (if i ∈ S then 0 else 1)
    simp only [S, mem_filter, mem_univ, true_and]
    split <;> omega
  · intro i j
    rw [Fin.eq_zero i]
    exact hE j

end OrderedSeparatingCut
end WP.V5.Spectral.SimpleOneEdge
