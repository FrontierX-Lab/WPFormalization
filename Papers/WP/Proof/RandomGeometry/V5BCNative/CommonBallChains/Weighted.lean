import Papers.WP.Proof.RandomGeometry.V5BCNative.CompletionOriginBarrier.ChildBarrier

/-! A finite metric chain with both endpoints in B_r cannot have a visited
point farther than r+half its total cost. No geodesic hypothesis is needed. -/
noncomputable section
namespace WP.V5.Brownian.BC.CommonBallChains

lemma finite_chain_distance_le_sum {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (p : Fin (n+1) → X) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n,dist (p i.castSucc) (p i.succ)≤b i) :
    dist (p 0) (p ⟨n,by omega⟩)≤∑ i : Fin n,b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i => p i.succ) (fun i => b i.succ) (fun i => hb i.succ)
    have h0 := hb 0
    have hd := dist_triangle (p 0) (p 1) (p ⟨n+1,by omega⟩)
    rw [Fin.sum_univ_succ]
    exact hd.trans (add_le_add h0 ht)

lemma finite_chain_split_distance_le_sum {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (p : Fin (n+1) → X) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n,dist (p i.castSucc) (p i.succ)≤b i) (j : Fin (n+1)) :
    dist (p 0) (p j)+dist (p j) (p ⟨n,by omega⟩)≤∑ i : Fin n,b i := by
  induction n with
  | zero => have hj : j=0 := Fin.ext (by omega);subst j;simp
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simpa only [dist_self,zero_add] using finite_chain_distance_le_sum (n+1) p b hb
    | succ j =>
      have ht := ih (fun i => p i.succ) (fun i => b i.succ) (fun i => hb i.succ) j
      have h0 := hb 0
      have hd := dist_triangle (p 0) (p 1) (p j.succ)
      rw [Fin.sum_univ_succ]
      have h0' : dist (p 0) (p 1)≤b 0 := h0
      have ht' : dist (p 1) (p j.succ)+dist (p j.succ) (p ⟨n+1,by omega⟩)≤∑ i : Fin n,b i.succ := ht
      linarith

theorem finite_chain_visited_distance {X : Type*} [PseudoMetricSpace X]
    (o : X) (r : ℝ) (n : ℕ) (p : Fin (n+1) → X) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n,dist (p i.castSucc) (p i.succ)≤b i)
    (h0 : dist o (p 0)≤r) (hn : dist o (p ⟨n,by omega⟩)≤r) (j : Fin (n+1)) :
    dist o (p j)≤r+(∑ i : Fin n,b i)/2 := by
  have hs := finite_chain_split_distance_le_sum n p b hb j
  have ht0 := dist_triangle o (p 0) (p j)
  have htn := dist_triangle o (p ⟨n,by omega⟩) (p j)
  rw [dist_comm (p ⟨n,by omega⟩) (p j)] at htn
  linarith

end WP.V5.Brownian.BC.CommonBallChains
