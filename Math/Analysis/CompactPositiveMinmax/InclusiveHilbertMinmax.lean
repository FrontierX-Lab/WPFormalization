module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Lean.Elab.Tactic.Omega

public section

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace WP.Analysis.CompactMinmax

variable {ι H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup T] [Module ℝ T]

/-- Bessel's inequality for normalized gradients gives the weighted spectral
energy bound from the corresponding weak Green pairings. -/
theorem weighted_coefficient_energy {K : Type*} [SeminormedAddCommGroup K]
    [InnerProductSpace ℝ K] (eigenvalue : ι → ℝ) (hEigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (c : ι → ℝ) (y : K) (g : {i : ι // 0 < eigenvalue i} → K) (hg : Orthonormal ℝ g)
    (hPair : ∀ i, ⟪g i, y⟫_ℝ = Real.sqrt (eigenvalue i.1) * c i.1) :
    Summable (fun i => eigenvalue i * (c i) ^ 2) ∧
      (∑' i, eigenvalue i * (c i) ^ 2) ≤ ‖y‖ ^ 2 := by
  classical
  have hnn : 0 ≤ (fun i => eigenvalue i * (c i) ^ 2) := fun i => mul_nonneg (hEigenvalue i) (sq_nonneg _)
  have hPartial (F : Finset ι) : (∑ i ∈ F, eigenvalue i * (c i) ^ 2) ≤ ‖y‖ ^ 2 := by
    let P : ι → Prop := fun i => 0 < eigenvalue i
    have hSmall : (∑ i ∈ F.filter P, eigenvalue i * (c i) ^ 2) = ∑ i ∈ F, eigenvalue i * (c i) ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi hnot
      have hzero : eigenvalue i = 0 := le_antisymm (le_of_not_gt
        (fun hp => hnot (Finset.mem_filter.mpr ⟨hi, hp⟩))) (hEigenvalue i)
      rw [hzero, zero_mul]
    rw [← hSmall, ← Finset.sum_subtype_eq_sum_filter]
    have hNorm (i : {i : ι // P i}) : ‖⟪g i, y⟫_ℝ‖ ^ 2 = eigenvalue i.1 * (c i.1) ^ 2 := by
      rw [hPair, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hEigenvalue i.1)]
    simpa only [hNorm] using (hg.sum_inner_products_le y (s := F.subtype P))
  exact ⟨summable_of_sum_le hnn hPartial, Real.tsum_le_of_sum_le hnn hPartial⟩

private theorem coefficient_parseval (b : HilbertBasis ι ℝ H) (x : H) :
    HasSum (fun i => (b.repr x i) ^ 2) (‖x‖ ^ 2) := by
  convert b.hasSum_inner_mul_inner x x using 1
  · funext i
    rw [b.repr_apply_apply, real_inner_comm (b i) x, pow_two]
  · exact (real_inner_self_eq_norm_sq x).symm

private theorem eq_zero_of_vanishing_lower_coefficients (b : HilbertBasis ι ℝ H)
    (eigenvalue : ι → ℝ) (s : ℝ) (x : H)
    (hEnergy : Summable (fun i => eigenvalue i * (b.repr x i) ^ 2))
    (hBound : (∑' i, eigenvalue i * (b.repr x i) ^ 2) ≤ s * ‖x‖ ^ 2)
    (hLow : ∀ i, eigenvalue i ≤ s → b.repr x i = 0) : x = 0 := by
  by_contra hx
  have hi : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    apply hx
    apply b.repr.injective
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := hi
  have hs : s < eigenvalue i := lt_of_not_ge (fun h => hi (hLow i h))
  have hle (j : ι) : s * (b.repr x j) ^ 2 ≤ eigenvalue j * (b.repr x j) ^ 2 := by
    by_cases hj : eigenvalue j ≤ s
    · simp only [hLow j hj, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (le_of_not_ge hj) (sq_nonneg _)
  have hSum := (coefficient_parseval b x).mul_left s
  have hlt := hSum.summable.tsum_lt_tsum hle
    (mul_lt_mul_of_pos_right hs (sq_pos_iff.mpr hi)) hEnergy
  exact (not_lt_of_ge hBound) (hSum.tsum_eq ▸ hlt)

private theorem finrank_le_lower_coefficients [FiniteDimensional ℝ T]
    (b : HilbertBasis ι ℝ H) (I : T →ₗ[ℝ] H) (hI : Function.Injective I)
    (eigenvalue : ι → ℝ) (s : ℝ) [Fintype {i : ι // eigenvalue i ≤ s}]
    (hEnergy : ∀ x : T, Summable (fun i => eigenvalue i * (b.repr (I x) i) ^ 2))
    (hBound : ∀ x : T, (∑' i, eigenvalue i * (b.repr (I x) i) ^ 2) ≤ s * ‖I x‖ ^ 2) :
    Module.finrank ℝ T ≤ Fintype.card {i : ι // eigenvalue i ≤ s} := by
  let L := {i : ι // eigenvalue i ≤ s}
  let record : T →ₗ[ℝ] (L → ℝ) :=
    LinearMap.pi (fun i => (innerSL ℝ (b i.1)).toLinearMap.comp I)
  have hInjective : Function.Injective record := by
    apply (injective_iff_map_eq_zero record).mpr
    intro x hx
    apply hI
    rw [map_zero]
    apply eq_zero_of_vanishing_lower_coefficients b eigenvalue s (I x) (hEnergy x) (hBound x)
    intro i hi
    have hc := congrFun hx (⟨i, hi⟩ : L)
    rw [b.repr_apply_apply]
    exact hc
  have h := LinearMap.finrank_le_finrank_of_injective hInjective
  rw [Module.finrank_pi] at h
  exact h

/-- An inclusive energy bound on a finite trial space gives that many
positive spectral directions, with at most one direction used at zero. -/
theorem exists_positive_basis_indices [FiniteDimensional ℝ T]
    (b : HilbertBasis ι ℝ H) (I : T →ₗ[ℝ] H) (hI : Function.Injective I)
    (eigenvalue : ι → ℝ) (hEigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hZero : ∀ i j, eigenvalue i = 0 → eigenvalue j = 0 → i = j) (s : ℝ)
    (hEnergy : ∀ x : T, Summable (fun i => eigenvalue i * (b.repr (I x) i) ^ 2))
    (hBound : ∀ x : T, (∑' i, eigenvalue i * (b.repr (I x) i) ^ 2) ≤ s * ‖I x‖ ^ 2) :
    Nonempty (Fin (Module.finrank ℝ T - 1) ↪ {i : ι // 0 < eigenvalue i ∧ eigenvalue i ≤ s}) := by
  classical
  let L := {i : ι // eigenvalue i ≤ s}
  let P := {i : ι // 0 < eigenvalue i ∧ eigenvalue i ≤ s}
  cases finite_or_infinite P with
  | inr hInfinite =>
    letI : Infinite P := hInfinite
    exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding P)⟩
  | inl hFinite =>
    letI : Finite P := hFinite
    letI : Fintype P := Fintype.ofFinite P
    let tag (i : L) : Option P :=
      if h : 0 < eigenvalue i.1 then some ⟨i.1, h, i.2⟩ else none
    have hTag : Function.Injective tag := by
      intro i j h
      by_cases hi : 0 < eigenvalue i.1 <;> by_cases hj : 0 < eigenvalue j.1
      · simp only [tag, dite_eq_left hi, dite_eq_left hj, Option.some.injEq] at h
        exact Subtype.ext (congrArg (fun k : P => k.val) h)
      · simp [tag, hi, hj] at h
      · simp [tag, hi, hj] at h
      · exact Subtype.ext (hZero i.1 j.1
          (le_antisymm (le_of_not_gt hi) (hEigenvalue i.1)) (le_antisymm (le_of_not_gt hj) (hEigenvalue j.1)))
    letI : Finite L := Finite.of_injective tag hTag
    letI : Fintype L := Fintype.ofFinite L
    have hD : Module.finrank ℝ T ≤ Fintype.card L :=
      finrank_le_lower_coefficients b I hI eigenvalue s hEnergy hBound
    have hC := Fintype.card_le_of_injective tag hTag
    rw [Fintype.card_option] at hC
    have hTotal : Module.finrank ℝ T ≤ Fintype.card P + 1 := hD.trans hC
    have h : Module.finrank ℝ T - 1 ≤ Fintype.card P := by omega
    exact ⟨(Fin.castLEEmb h).trans (Fintype.equivFin P).symm.toEmbedding⟩

end WP.Analysis.CompactMinmax
