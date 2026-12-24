import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPhysicalLeafSlots

/-! For the actual chart fibre, cyclic movement in the original patch
order counts the choices once each once the incoming chart is unique. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open scoped ENNReal

/-- Actual chart slots with a unique incoming representative and
injective cyclic continuation occur once in their original order. -/
theorem chartSlotEquiv_of_unique_incoming {A : Type*} (f : A → A) (hInj : Function.Injective f)
    (rank degree : A → ℕ) (hLt : ∀ a, rank a < degree a)
    (hDegree : ∀ a, degree (f a) = degree a)
    (hStep : ∀ a, rank (f a) = if rank a = 0 then degree a - 1 else rank a - 1)
    (hIncoming : ∃! a, rank a = 0) :
    ∃ (d : ℕ) (e : A ≃ Fin d), 0 < d ∧
      (∀ a, degree a = d) ∧ ∀ a, (e a).val = rank a := by
  obtain ⟨a₀,ha₀,hUnique⟩ := hIncoming
  let d := degree a₀
  have hd : 0 < d := by
    have h := hLt a₀
    rwa [ha₀] at h
  have hIterDegree (n : ℕ) (a : A) : degree ((f^[n]) a) = degree a := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply,ih,hDegree]
  have hForward (n : ℕ) (a : A) (h : n ≤ rank a) : rank ((f^[n]) a) = rank a - n := by
    induction n generalizing a with
    | zero => rw [Function.iterate_zero_apply,Nat.sub_zero]
    | succ n ih =>
      have hp : rank a ≠ 0 := by omega
      have hs : rank (f a) = rank a - 1 := by rw [hStep,ite_eq_right hp]
      have hn : n ≤ rank (f a) := by rw [hs]; omega
      rw [Function.iterate_succ_apply,ih (f a) hn,hs]
      omega
  have hToZero (a : A) : (f^[rank a]) a = a₀ := by
    apply hUnique
    exact (hForward _ _ le_rfl).trans (Nat.sub_self _)
  have hD (a : A) : degree a = d := by
    rw [← hIterDegree (rank a) a,hToZero]
  let r (a : A) : Fin d := ⟨rank a, hD a ▸ hLt a⟩
  have hRI : Function.Injective r := by
    intro a b h
    have hEq : rank a = rank b := congrArg Fin.val h
    have hb := hToZero b
    rw [← hEq] at hb
    exact (hInj.iterate (rank a)) ((hToZero a).trans hb.symm)
  have hRS : Function.Surjective r := by
    intro j
    by_cases hj : j.val = 0
    · exact ⟨a₀,Fin.ext (ha₀.trans hj.symm)⟩
    · have hFirst : rank (f a₀) = d - 1 := by rw [hStep,ite_eq_left ha₀]
      have hBound : d - 1 - j.val ≤ rank (f a₀) := by rw [hFirst]; omega
      refine ⟨(f^[d - 1 - j.val]) (f a₀),Fin.ext ?_⟩
      change rank ((f^[d - 1 - j.val]) (f a₀)) = j.val
      rw [hForward _ _ hBound,hFirst]
      have hJ := j.isLt
      omega
  exact ⟨d,Equiv.ofBijective r ⟨hRI,hRS⟩,hd,hD,fun _ => rfl⟩

/-- Boundary-degree normalization gives mass one to the actual finite
chart fibre after each of its original slots is counted exactly once. -/
theorem inverseDegree_tsum_of_chartSlotEquiv {A : Type*} (degree : A → ℕ)
    (d : ℕ) (hD : 0 < d) (e : A ≃ Fin d) (h : ∀ a, degree a = d) :
    ∑' a, (degree a : ℝ≥0∞)⁻¹ = 1 := by
  let := Fintype.ofEquiv (Fin d) e.symm
  have hCard : Fintype.card A = d := (Fintype.card_congr e).trans (Fintype.card_fin d)
  simp_rw [h]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul]
  have h0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  exact ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top d)

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
