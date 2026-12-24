import Papers.WP.Proof.AlgebraicGeometry.ActualBranchSeparableOrbit

/-! Integral separation of the diagonal in a finite Galois extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {F L : Type} [Field F] [Field L] [Algebra F L]

local notation "G" => L ≃ₐ[F] L

variable (W : ValuationSubring L)

local notation "D" => boundedRing F W


theorem expansion {b : L} (hb : b ∈ D) (s : Finset (G)) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → D), ∀ τ : G,
      (∏ σ ∈ s, (τ b - σ b)) = ∑ i, (u i).val * τ (v i).val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, ?_⟩
    intro τ
    simp
  | insert σ s hσ ih =>
    obtain ⟨I, _, u, v, he⟩ := ih
    let a : D := ⟨b, hb⟩
    let c : D := ⟨σ b, bounded_action W hb σ⟩
    refine ⟨I ⊕ I, inferInstance, Sum.elim u (fun i => -c * u i),
      Sum.elim (fun i => a * v i) v, ?_⟩
    intro τ
    rw [Finset.prod_insert hσ, he, sub_eq_add_neg, add_mul, Finset.mul_sum,
      Finset.mul_sum, Fintype.sum_sum_type]
    apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro i _
    · change τ b * ((u i).val * τ (v i).val) = (u i).val * τ (b * (v i).val)
      rw [map_mul, mul_left_comm]
    · exact (mul_assoc _ _ _).symm

variable [FiniteDimensional F L] [CharZero (IsLocalRing.ResidueField W)]

open Classical in
theorem diagonal_expansion
    (hv : ∀ (n : ℕ), 0 < n → ∀ b : F, ∃ c : F,
      W.valuation (algebraMap F L c) ^ n = W.valuation (algebraMap F L b)) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → D), ∀ τ : G,
      (∑ i, (u i).val * τ (v i).val) = if τ = 1 then (1 : L) else 0 := by
  classical
  obtain ⟨b, hb, hs⟩ := separable_orbit W hv
  let s := (Finset.univ : Finset (G)).erase 1
  let d := ∏ σ ∈ s, (b - σ b)
  have hd (τ : G) : W.valuation (τ d) = 1 := by
    unfold d
    rw [map_prod, map_prod]
    apply Finset.prod_eq_one
    intro σ hσ
    rw [map_sub, ← AlgEquiv.mul_apply]
    apply hs
    exact fun he => (Finset.ne_of_mem_erase hσ)
      (mul_left_cancel (he.symm.trans (mul_one τ).symm))
  have hn : d ≠ 0 := (map_ne_zero W.valuation).mp ((hd 1).trans_ne one_ne_zero)
  let c : D := ⟨d⁻¹, fun τ => (W.valuation_le_one_iff _).mp
    (by rw [map_inv₀, map_inv₀, hd, inv_one])⟩
  obtain ⟨I, _, u, v, he⟩ := expansion W hb s
  refine ⟨I, inferInstance, fun i => c * u i, v, ?_⟩
  intro τ
  simp only [Subring.coe_mul, mul_assoc, ← Finset.mul_sum, ← he]
  split
  · rename_i h
    subst τ
    exact inv_mul_cancel₀ hn
  · rename_i h
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (sub_self _), mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
