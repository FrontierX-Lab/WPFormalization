import Papers.WP.Proof.Spectral.WeilPetersson.OrbitPartition

/-! Boundary counts on a block after gluing a family of cut edges. -/

noncomputable section
set_option autoImplicit false
open Function Finset

namespace WP.External.MulticurveCutData

variable {n r q : ℕ} {D : MulticurveCutData n r} {ι : Fin q ↪ Fin r}

variable {E : MulticurveCutData n q}

private theorem count_over_block {X : Type} [Fintype X] {m k : ℕ}
    (f : X → Fin m) (a : Fin m → Fin k) (c : Fin k) :
    (∑ v ∈ univ.filter (fun v => a v = c), Fintype.card {x : X // f x = v}) =
      (univ.filter (fun x => a (f x) = c)).card := by
  simp_rw [Fintype.card_subtype]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_filter, mem_univ, true_and]

open Classical in
private theorem count_endpoints (ι : Fin q ↪ Fin r)
    (m : Fin D.components → Fin E.components) (flip : Fin q → Bool)
    (he : ∀ e j, E.edgeVertex (e, j) =
      m (D.edgeVertex (ι e, if flip e then j.rev else j)))
    (hd : ∀ e : Fin r, e ∉ Set.range ι →
      m (D.edgeVertex (e,0)) = m (D.edgeVertex (e,1)))
    (c : Fin E.components) :
    (univ.filter (fun a => m (D.edgeVertex a) = c)).card =
      (univ.filter (fun a => E.edgeVertex a = c)).card + 2 *
        (univ.filter (fun e => e ∉ Set.range ι ∧ m (D.edgeVertex (e,0)) = c)).card := by
  let F := fun e : Fin r => ∑ j : Fin 2, if m (D.edgeVertex (e, j)) = c then 1 else 0
  have hret : univ.filter (fun i => i ∈ Set.range ι) = univ.image ι := by
    ext i
    simp
  have hs := sum_filter_add_sum_filter_not univ (fun i => i ∈ Set.range ι) F
  rw [hret,sum_image ι.injective.injOn] at hs
  have hf : (univ.filter (fun a => m (D.edgeVertex a) = c)).card = ∑ i, F i := by
    rw [card_filter, Fintype.sum_prod_type]
  rw [hf, ← hs]
  apply congrArg₂ (· + ·)
  · rw [card_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    unfold F
    rw [Fin.sum_univ_two, Fin.sum_univ_two, he, he]
    cases h : flip i
    · rfl
    · exact add_comm _ _
  · rw [← filter_filter, card_filter, Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    unfold F
    rw [Fin.sum_univ_two, ← hd i (mem_filter.mp hi).2, two_mul]

open Classical in
theorem sum_boundaryCount_block (ι : Fin q ↪ Fin r)
    (m : Fin D.components → Fin E.components) (flip : Fin q → Bool)
    (hc : ∀ j, E.cuspVertex j = m (D.cuspVertex j))
    (he : ∀ e j, E.edgeVertex (e, j) =
      m (D.edgeVertex (ι e, if flip e then j.rev else j)))
    (hd : ∀ e : Fin r, e ∉ Set.range ι →
      m (D.edgeVertex (e,0)) = m (D.edgeVertex (e,1)))
    (c : Fin E.components) :
    (∑ a ∈ univ.filter (fun a => m a = c), D.boundaryCount a) =
      E.boundaryCount c + 2 *
        (univ.filter (fun e => e ∉ Set.range ι ∧ m (D.edgeVertex (e,0)) = c)).card := by
  simp only [WP.Critical.CutGraphData.boundaryCount_eq, WP.Critical.CutGraphData.cuspCount,
    WP.Critical.CutGraphData.degree, sum_add_distrib]
  rw [count_over_block D.cuspVertex, count_over_block D.edgeVertex,
    count_endpoints ι m flip he hd, Fintype.card_subtype, Fintype.card_subtype, add_assoc]
  simp_rw [hc]

end WP.External.MulticurveCutData
