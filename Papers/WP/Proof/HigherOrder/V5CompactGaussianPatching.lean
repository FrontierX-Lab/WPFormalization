import Papers.WP.Proof.Analysis.CompactGaussianPatching

/-! A finite subcover preserves the same error and source budget while giving
single-factorial control on a linear order window. The cutoff is fixed before
all asymptotic and order parameters; constants may depend on that cutoff. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma compact_gevrey_one_remainder_patching {α : Type*} [TopologicalSpace α]
    (S : Set α) (hS : IsCompact S)
    (err : α → ℝ → ℝ → ℕ → ℕ → ℝ) (budget : ℝ → ℕ → ℕ → Prop)
    (hlocal : ∀ x ∈ S, ∃ (U : Set α) (ρ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < ρ ∧
      ∀ τ ∈ Ioc (0 : ℝ) ρ, ∃ A E c H : ℝ,
        0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < H ∧
        ∀ y ∈ S ∩ U, ∀ h : ℝ, H ≤ h → ∀ J N : ℕ, N ≤ J →
          budget h J N → (N : ℝ) ≤ c * h →
          err y τ h J N ≤ A * E^(N+1) * ((N+1).factorial : ℝ) / h^(N+1)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ ∈ Ioc (0 : ℝ) ρ, ∃ A E c H : ℝ,
      0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < H ∧
      ∀ y ∈ S, ∀ h : ℝ, H ≤ h → ∀ J N : ℕ, N ≤ J →
        budget h J N → (N : ℝ) ≤ c * h →
        err y τ h J N ≤ A * E^(N+1) * ((N+1).factorial : ℝ) / h^(N+1) := by
  classical
  choose U ρ hU hUx hρ hest using fun x : S => hlocal x x.property
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun x : S => U x) hU (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hUx ⟨x,hx⟩⟩)
  let ρ0 : ℝ := ∏ x ∈ t, min 1 (ρ x)
  have hρ0 : 0 < ρ0 := Finset.prod_pos (fun x hx => lt_min zero_lt_one (hρ x))
  have hρle (x : S) (hx : x ∈ t) : ρ0 ≤ ρ x :=
    (finite_positive_product_le_factor t ρ (fun y hy => hρ y) x hx).2
  refine ⟨ρ0,hρ0,?_⟩
  intro τ hτ
  have hτx (x : S) (hx : x ∈ t) : τ ∈ Ioc (0 : ℝ) (ρ x) :=
    ⟨hτ.1,hτ.2.trans (hρle x hx)⟩
  choose A E c H hA hE hc hH he using
    fun x : {x : S // x ∈ t} => hest x.val τ (hτx x.val x.property)
  let A0 : ℝ := 1 + ∑ x : {x : S // x ∈ t}, A x
  let E0 : ℝ := 1 + ∑ x : {x : S // x ∈ t}, E x
  let c0 : ℝ := ∏ x : {x : S // x ∈ t}, min 1 (c x)
  let H0 : ℝ := 1 + ∑ x : {x : S // x ∈ t}, H x
  have hA0 : 0 < A0 := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun x hx => (hA x).le))
  have hE0 : 0 < E0 := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun x hx => (hE x).le))
  have hc0 : 0 < c0 := Finset.prod_pos (fun x hx => lt_min zero_lt_one (hc x))
  have hH0 : 0 < H0 := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun x hx => (hH x).le))
  have hAle (x : {x : S // x ∈ t}) : A x ≤ A0 := by
    have hh : A x ≤ ∑ y : {x : S // x ∈ t}, A y :=
      Finset.single_le_sum (fun y hy => (hA y).le) (Finset.mem_univ _)
    change A x ≤ 1 + ∑ y : {x : S // x ∈ t}, A y
    linarith only [hh]
  have hEle (x : {x : S // x ∈ t}) : E x ≤ E0 := by
    have hh : E x ≤ ∑ y : {x : S // x ∈ t}, E y :=
      Finset.single_le_sum (fun y hy => (hE y).le) (Finset.mem_univ _)
    change E x ≤ 1 + ∑ y : {x : S // x ∈ t}, E y
    linarith only [hh]
  have hcle (x : {x : S // x ∈ t}) : c0 ≤ c x :=
    (finite_positive_product_le_factor Finset.univ c (fun y hy => hc y) x
      (Finset.mem_univ _)).2
  have hHle (x : {x : S // x ∈ t}) : H x ≤ H0 := by
    have hh : H x ≤ ∑ y : {x : S // x ∈ t}, H y :=
      Finset.single_le_sum (fun y hy => (hH y).le) (Finset.mem_univ _)
    change H x ≤ 1 + ∑ y : {x : S // x ∈ t}, H y
    linarith only [hh]
  refine ⟨A0,E0,c0,H0,hA0,hE0,hc0,hH0,?_⟩
  intro y hy h hh J N hNJ hbudget hN
  obtain ⟨x,hxt,hyU⟩ := mem_iUnion₂.mp (ht hy)
  let xi : {x : S // x ∈ t} := ⟨x,hxt⟩
  have hhpos : 0 < h := hH0.trans_le hh
  have hNx : (N : ℝ) ≤ c xi * h :=
    hN.trans (mul_le_mul_of_nonneg_right (hcle xi) hhpos.le)
  have herr := he xi y ⟨hy,hyU⟩ h ((hHle xi).trans hh) J N hNJ hbudget hNx
  apply herr.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg hhpos.le _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul (hAle xi) (pow_le_pow_left₀ (hE xi).le (hEle xi) _)
    (pow_nonneg (hE xi).le _) hA0.le
end WP.Analysis.V5
