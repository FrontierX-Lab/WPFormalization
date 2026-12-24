import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The surface index estimate from growth of the Euler characteristic.
Only integral classes of degree zero need cohomological estimates. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations

private theorem euler_leading_nonpos (a b c q : ℝ) (hc : 0 ≤ c)
    (h₀ h₁ h₂ : ℕ → ℕ)
    (hχ : ∀ m : ℕ, (h₀ m : ℝ) - h₁ m + h₂ m =
      a + b * m + (m : ℝ) * m * q / 2)
    (hb : ∀ m : ℕ, (h₀ m : ℝ) + h₂ m ≤ c * (m + 1)) : q ≤ 0 := by
  by_contra! hq
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (2 * c - b + |a|)) / q)
  let m := n + 1
  have hm : (1 : ℝ) ≤ m := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx : 2 * (2 * c - b + |a|) < (m : ℝ) * q := by
    apply (div_lt_iff₀ hq).mp
    exact hn.trans_le (Nat.cast_le.mpr (Nat.le_succ n))
  have hp := mul_lt_mul_of_pos_left hx (lt_of_lt_of_le zero_lt_one hm)
  have hs := mul_le_mul_of_nonneg_left hm (abs_nonneg a)
  have ht := mul_le_mul_of_nonneg_left hm hc
  linarith only [hp, hs, ht, neg_le_abs a, hχ m, hb m, Nat.cast_nonneg (α := ℝ) (h₁ m)]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def dividedClasses (D : AddSubgroup V) : AddSubmonoid V where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ D}
  zero_mem' := ⟨1, Nat.zero_lt_one, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, mul_comm m n, mul_smul]
    exact D.add_mem (D.nsmul_mem hx m) (D.nsmul_mem hy n)

private theorem primitive_bound_real (D : AddSubgroup V)
    (Q : QuadraticForm ℝ V) (hQ : Continuous Q) (h : ∀ x ∈ D, Q x ≤ 0)
    (x : V) (hx : x ∈ Submodule.span ℝ (D : Set V)) : Q x ≤ 0 := by
  let S := dividedClasses D
  have hS : (S : Set V) ⊆ {v | Q v ≤ 0} := by
    rintro y ⟨n, hn, hy⟩
    have hq := h _ hy
    rw [← Nat.cast_smul_eq_nsmul ℝ, Q.map_smul, smul_eq_mul] at hq
    exact nonpos_of_mul_nonpos_right hq (by positivity)
  have hC : (S.topologicalClosure : Set V) ⊆ {v | Q v ≤ 0} :=
    closure_minimal hS (isClosed_le hQ continuous_const)
  have hd : ∀ a : ℝ, a • x ∈ S.topologicalClosure := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro a
      have hclosed : IsClosed {r : ℝ | r • y ∈ S.topologicalClosure} :=
        S.isClosed_topologicalClosure.preimage (continuous_id.smul continuous_const)
      apply closure_minimal _ hclosed (Rat.denseRange_cast a)
      rintro _ ⟨r, rfl⟩
      apply S.le_topologicalClosure
      refine ⟨r.den, r.den_pos, ?_⟩
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Rat.cast_def,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_ne_zero), Int.cast_smul_eq_zsmul]
      exact D.zsmul_mem hy r.num
    | zero => intro a; rw [smul_zero]; exact S.topologicalClosure.zero_mem
    | add y z _ _ ih ik =>
      intro a
      rw [smul_add]
      exact S.topologicalClosure.add_mem (ih a) (ik a)
    | smul r y _ ih =>
      intro a
      rw [smul_smul]
      exact ih (a * r)
  have h1 := hd 1
  rw [one_smul] at h1
  exact hC h1

/-- A quadratic Euler polynomial and linear growth of the two outer
cohomology dimensions on the primitive lattice imply index at most one.
The degree functional need not be nonzero and the form may be degenerate. -/
theorem actualSurfaceIndexOfEulerGrowth [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Continuous Q) (L : V →ₗ[ℝ] ℝ)
    (D : AddSubgroup V) (hspan : L.ker ≤ Submodule.span ℝ (D : Set V))
    (hχ : ∀ x ∈ D, ∃ (a b c : ℝ) (h₀ h₁ h₂ : ℕ → ℕ), 0 ≤ c ∧
      (∀ m : ℕ, (h₀ m : ℝ) - h₁ m + h₂ m =
        a + b * m + (m : ℝ) * m * Q x / 2) ∧
      (∀ m : ℕ, (h₀ m : ℝ) + h₂ m ≤ c * (m + 1))) :
    sigPos Q ≤ 1 := by
  have hd (x : V) (hx : x ∈ D) : Q x ≤ 0 := by
    obtain ⟨a, b, c, h₀, h₁, h₂, hc, he, hb⟩ := hχ x hx
    exact euler_leading_nonpos a b c (Q x) hc h₀ h₁ h₂ he hb
  have hk : ∀ x ∈ L.ker, Q x ≤ 0 :=
    fun x hx => primitive_bound_real D Q hQ hd x (hspan hx)
  have hindex := QuadraticForm.sigPos_add_finrank_le_of_nonpos hk
  have hr := L.finrank_range_add_finrank_ker
  have hle : Module.finrank ℝ L.range ≤ 1 := by
    simpa only [Module.finrank_self] using L.range.finrank_le
  exact (Nat.le_of_add_le_add_right (hindex.trans_eq hr.symm)).trans hle

end WP.NefFoundations
