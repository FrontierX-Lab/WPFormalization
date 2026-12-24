import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeBalance

/-! Holding at most half as many axes as the genus leaves two consecutive upper degrees. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound

open Universal

def band (a i : ℤ) : Prop := i = 2 ∨ i = a ∨ i = a + 1

instance (a i : ℤ) : Decidable (band a i) := by unfold band; infer_instance

def outside (a : ℤ) : List ℤ → List ℕ
  | [] => []
  | i :: d => if band a i then outside a d else i.toNat :: outside a d

theorem split_at (a : ℤ) (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i) :
    ∃ e : List ℤ, d.Perm ((outside a d).map Int.ofNat ++ e) ∧ ∀ i ∈ e, band a i := by
  induction d with
  | nil => exact ⟨[],List.Perm.refl _,by simp⟩
  | cons i d ih =>
    obtain ⟨e,he,ht⟩ := ih fun j hj => hd j (List.mem_cons_of_mem i hj)
    rw [outside]
    split
    next h =>
      refine ⟨i :: e,(he.cons i).trans List.perm_middle.symm,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hy
      · exact h
      exact ht _ hy
    next =>
      refine ⟨e,?_,ht⟩
      rw [List.map_cons,Int.ofNat_eq_natCast,Int.toNat_of_nonneg
        (by have := hd i List.mem_cons_self; omega)]
      exact he.cons i

private theorem budget (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i) :
    4 * ((outside 3 d).length : ℤ) + 2 * (outside 5 d).length ≤ d.sum - d.length := by
  induction d with
  | nil => simp [outside]
  | cons i d ih =>
    have h := ih fun j hj => hd j (List.mem_cons_of_mem i hj)
    have hi := hd i List.mem_cons_self
    rw [outside,outside,List.sum_cons,List.length_cons]
    unfold band
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem split_band {g : ℕ} (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i)
    (hs : d.sum = 3 * (g : ℤ) - 3 + d.length) :
    ∃ (p : List ℕ) (e : List ℤ) (a : ℤ), d.Perm (p.map Int.ofNat ++ e) ∧
      p.length ≤ (g - 1) / 2 ∧ 3 ≤ a ∧ ∀ i ∈ e, band a i := by
  have h := budget d hd
  by_cases h₃ : (outside 3 d).length ≤ (g - 1) / 2
  · obtain ⟨e,he,ht⟩ := split_at 3 d hd
    exact ⟨_,e,3,he,h₃,le_rfl,ht⟩
  obtain ⟨e,he,ht⟩ := split_at 5 d hd
  exact ⟨outside 5 d,e,5,he,by omega,by decide,ht⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound
