import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Chain

/-! Algebra of the original finite-chain infimum, before using incidence or escape. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot DecorationPath

private theorem graftedLinkCost_comm (g : GraftedData) (x y : GraftRawPoint g) :
    graftedLinkCost g x y = graftedLinkCost g y x := by
  classical
  by_cases h : graftedGluePair g x y ∨ graftedGluePair g y x
  · simp only [graftedLinkCost, ite_eq_left h, ite_eq_left (h.elim Or.inr Or.inl)]
  · have h' : ¬(graftedGluePair g y x ∨ graftedGluePair g x y) :=
      fun hh => h (hh.elim Or.inr Or.inl)
    by_cases hxy : x.1 = y.1
    · simp only [graftedLinkCost, ite_eq_right h, ite_eq_right h', ite_eq_left hxy,
        ite_eq_left hxy.symm, edist_comm]
    · simp only [graftedLinkCost, ite_eq_right h, ite_eq_right h', ite_eq_right hxy,
        ite_eq_right (Ne.symm hxy)]

open Classical in
private theorem distance_formula (g : GraftedData) (a b : GraftRawPoint g) :
    graftedChainEDistance g a b = ⨅ n : ℕ, ⨅ p : Fin (n + 1) → GraftRawPoint g,
      if p 0 = a ∧ p (Fin.last n) = b then
        ∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ) else ∞ := rfl

private theorem distance_le_chain (g : GraftedData) (n : ℕ) (p : Fin (n + 1) → GraftRawPoint g) :
    graftedChainEDistance g (p 0) (p (Fin.last n)) ≤
      ∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ) := by
  classical
  rw [distance_formula]
  exact iInf_le_of_le n (iInf_le_of_le p (by simp))

theorem graftedChainEDistance_self (g : GraftedData) (x : GraftRawPoint g) :
    graftedChainEDistance g x x = 0 := by
  have h := distance_le_chain g 0 (fun _ => x)
  exact le_antisymm (by simpa using h) bot_le

theorem graftedChainEDistance_comm (g : GraftedData) (x y : GraftRawPoint g) :
    graftedChainEDistance g x y = graftedChainEDistance g y x := by
  classical
  suffices h : ∀ a b, graftedChainEDistance g a b ≤ graftedChainEDistance g b a from
    le_antisymm (h x y) (h y x)
  intro a b
  rw [distance_formula g b a]
  refine le_iInf₂ fun n p => ?_
  by_cases hp : p 0 = b ∧ p (Fin.last n) = a
  · have he := distance_le_chain g n (p ∘ Fin.rev)
    simp only [Function.comp_apply, Fin.rev_zero, Fin.rev_last, hp.1, hp.2,
      Fin.rev_castSucc, Fin.rev_succ] at he
    rw [ite_eq_left hp]
    refine he.trans_eq ?_
    simp_rw [graftedLinkCost_comm g (p (Fin.rev _).succ)]
    exact Equiv.sum_comp Fin.revPerm (fun i : Fin n =>
      graftedLinkCost g (p i.castSucc) (p i.succ))
  · simp only [ite_eq_right hp, le_top]

private def splice {α : Type*} {n m : ℕ} (p : Fin (n + 1) → α) (q : Fin (m + 1) → α)
    (i : Fin (n + m + 1)) : α :=
  if h : i.val ≤ n then p ⟨i.val, by omega⟩ else q ⟨i.val - n, by omega⟩

private theorem splice_left {α : Type*} {n m : ℕ}
    (p : Fin (n + 1) → α) (q : Fin (m + 1) → α) (i : Fin (n + 1)) :
    splice p q ⟨i.val, by omega⟩ = p i := by
  have hi : i.val ≤ n := by omega
  simp only [splice, dite_eq_left hi]

private theorem splice_right {α : Type*} {n m : ℕ}
    (p : Fin (n + 1) → α) (q : Fin (m + 1) → α) (h : p (Fin.last n) = q 0)
    (i : Fin (m + 1)) : splice p q ⟨n + i.val, by omega⟩ = q i := by
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    subst i
    have hn : n+((0 : Fin (m + 1)).val) ≤ n := by simp
    rw [splice, dite_eq_left hn]
    exact (congrArg p (Fin.ext (by simp))).trans h
  · have hn : ¬ n + i.val ≤ n := by omega
    rw [splice, dite_eq_right hn]
    congr 1
    apply Fin.ext
    simp

private theorem splice_sum (g : GraftedData) {n m : ℕ}
    (p : Fin (n + 1) → GraftRawPoint g) (q : Fin (m + 1) → GraftRawPoint g)
    (h : p (Fin.last n) = q 0) :
    (∑ i : Fin (n + m), graftedLinkCost g (splice p q i.castSucc) (splice p q i.succ)) =
      (∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ)) +
        ∑ i : Fin m, graftedLinkCost g (q i.castSucc) (q i.succ) := by
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ (graftedLinkCost g) (splice_left p q i.castSucc) (splice_left p q i.succ)
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ (graftedLinkCost g) (splice_right p q h i.castSucc)
      (splice_right p q h i.succ)

theorem graftedChainEDistance_triangle (g : GraftedData) (x y z : GraftRawPoint g) :
    graftedChainEDistance g x z ≤ graftedChainEDistance g x y + graftedChainEDistance g y z := by
  classical
  rw [distance_formula g x y, distance_formula g y z, ENNReal.iInf_add]
  refine le_iInf fun n => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun m => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  by_cases hp : p 0 = x ∧ p (Fin.last n) = y
  · by_cases hq : q 0 = y ∧ q (Fin.last m) = z
    · rw [ite_eq_left hp, ite_eq_left hq, ←splice_sum g p q (hp.2.trans hq.1.symm)]
      have ha : splice p q 0 = x := (splice_left p q 0).trans hp.1
      have hb : splice p q (Fin.last (n + m)) = z :=
        (splice_right p q (hp.2.trans hq.1.symm) (Fin.last m)).trans hq.2
      simpa only [ha, hb] using distance_le_chain g (n + m) (splice p q)
    · simp only [ite_eq_right hq, add_top, le_top]
  · simp only [ite_eq_right hp, top_add, le_top]

theorem graftedChainEDistance_finite_within (g : GraftedData)
    (v : GraftVertex g) (a b : Geometry.Triangle) :
    graftedChainEDistance g (v,a) (v,b) ≠ ∞ :=
  ne_of_lt ((chainEDistance_within_le g v a b).trans_lt (edist_lt_top _ _))

end WP.V5.Brownian.BC.GraftDeterministic
