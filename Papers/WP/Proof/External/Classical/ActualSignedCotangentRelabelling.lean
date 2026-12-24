import Papers.WP.Proof.External.Classical.ActualSignedForgetfulPairings

/-!
# Symmetry from relabelling cotangent lines

Permutation of lists is transported to a bijection of their finite index
types, including repeated entries. The geometric input is pullback of
each cotangent class and invariance of integration under relabelling.
-/

noncomputable section
set_option autoImplicit false

universe u
namespace WP.External.TopPairing

/-- For each relabelling the pullback preserves the integral and transports
the individual cotangent classes. No equality between numbers is assumed. -/
def CotangentRelabelling (D : ∀ g n, DMClasses.{u} g n) : Prop :=
  ∀ g n, Stable g n → ∀ σ : Equiv.Perm (Fin n),
    ∃ f : (D g n).Carrier →+* (D g n).Carrier,
      (∀ a, (D g n).integral (f a) = (D g n).integral a) ∧
      ∀ i, f ((D g n).psi i) = (D g n).psi (σ i)

private theorem perm_indices {d e : List ℤ} (he : d.Perm e) :
    ∃ σ : Fin d.length ≃ Fin e.length, ∀ i : Fin d.length, d[i] = e[σ i] := by
  induction he with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons x d e _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    let τ := (finSuccEquiv d.length).trans
      ((Equiv.optionCongr σ).trans (finSuccEquiv e.length).symm)
    refine ⟨τ, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [τ]
    · simpa [τ] using hσ j
  | swap x y d =>
    let τ : Equiv.Perm (Fin (d.length + 2)) := Equiv.swap 0 1
    refine ⟨τ, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [τ]
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp [τ]
      · have h0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have h1 : k.succ.succ ≠ 1 := by
          intro he
          have hx := congrArg Fin.val he
          simp at hx
        have hτ : τ k.succ.succ = k.succ.succ := Equiv.swap_apply_of_ne_of_ne h0 h1
        exact congrArg (fun j : Fin (d.length + 2) => (x :: y :: d)[j.val]'j.isLt) hτ.symm
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ, hσ⟩ := ih₁
    obtain ⟨τ, hτ⟩ := ih₂
    exact ⟨σ.trans τ, fun i => (hσ i).trans (hτ (σ i))⟩

private theorem integral_relabel (D : ∀ g n, DMClasses.{u} g n) (h : CotangentRelabelling D)
    (g n m : ℕ) (hs : Stable g n) (a : Fin n → ℕ) (b : Fin m → ℕ)
    (σ : Fin n ≃ Fin m) (hσ : ∀ i, a i = b (σ i)) :
    (D g n).integral (∏ i, (D g n).psi i ^ a i) =
      (D g m).integral (∏ i, (D g m).psi i ^ b i) := by
  have he : n = m := by simpa using Fintype.card_congr σ
  subst m
  obtain ⟨f, hI, hf⟩ := h g n hs σ
  rw [← hI, map_prod f]
  simp_rw [map_pow f, hf, hσ]
  exact congrArg (D g n).integral (σ.prod_comp (fun i => (D g n).psi i ^ b i))

/-- Permutation invariance on all signed lists, without numerical comparison or DVV. -/
theorem geometricPsi_symmetry (D : ∀ g n, DMClasses.{u} g n) (h : CotangentRelabelling D)
    (g : ℕ) (d e : List ℤ) (he : d.Perm e) :
    geometricPsi D g d = geometricPsi D g e := by
  have heq : (Stable g d.length ∧ ∀ k ∈ d, 0 ≤ k) ↔
      (Stable g e.length ∧ ∀ k ∈ e, 0 ≤ k) := by
    simp only [he.length_eq, he.mem_iff]
  by_cases hd : Stable g d.length ∧ ∀ k ∈ d, 0 ≤ k
  · obtain ⟨hs, hn⟩ := heq.mp hd
    rw [geometricPsi_of_nonneg D g d hd.1 hd.2, geometricPsi_of_nonneg D g e hs hn]
    obtain ⟨σ, hσ⟩ := perm_indices he
    exact integral_relabel D h g d.length e.length hd.1 _ _ σ
      (fun i => congrArg Int.toNat (hσ i))
  · rw [geometricPsi, geometricPsi, ite_eq_right hd, ite_eq_right (heq.not.mp hd)]

end WP.External.TopPairing
