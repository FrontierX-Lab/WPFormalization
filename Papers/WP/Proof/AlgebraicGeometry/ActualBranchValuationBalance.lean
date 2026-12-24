import Papers.WP.Proof.AlgebraicGeometry.ActualFibrewiseFiniteStableBranchedCover

/-! At any root of an algebraic relation two leading values coincide. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial

variable {F L Γ : Type} [Field F] [Field L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

theorem balanced_terms {s : Finset ℕ} {a : ℕ → L} (hs : ∑ i ∈ s, a i = 0)
    (h : ∃ i ∈ s, a i ≠ 0) :
    ∃ i j, i < j ∧ v (a i) = v (a j) ∧ v (a i) ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := h
  obtain ⟨j, hj, hjm⟩ := s.exists_max_image (fun i => v (a i)) ⟨i, hi⟩
  have hjn : v (a j) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((_root_.map_ne_zero v).mpr hne)) (hjm i hi))
  have h' : ¬ ∀ l ∈ s \ {j}, v (a l) < v (a j) := by
    intro h'
    have he := v.map_sum_eq_of_lt hj h'
    rw [hs, map_zero] at he
    exact hjn he.symm
  push Not at h'
  obtain ⟨l, hl, hlm⟩ := h'
  obtain ⟨hl, hlj⟩ := Finset.mem_sdiff.mp hl
  have he := le_antisymm (hjm l hl) hlm
  rcases lt_or_gt_of_ne (mt Finset.mem_singleton.mpr hlj) with hlt | hgt
  · exact ⟨l, j, hlt, he, he.symm ▸ hjn⟩
  · exact ⟨j, l, hgt, he.symm, hjn⟩

theorem algebraic_value_pow {x : L} (hx : x ≠ 0) (ha : IsAlgebraic F x) :
    ∃ (n : ℕ) (b : F), 0 < n ∧ v x ^ n = v (algebraMap F L b) := by
  obtain ⟨p, hp, he⟩ := ha
  rw [aeval_eq_sum_range] at he
  have hn : p.coeff p.natDegree • x ^ p.natDegree ≠ 0 := by
    rw [Algebra.smul_def]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hp)) (pow_ne_zero _ hx)
  obtain ⟨i, j, hij, h, hd⟩ := balanced_terms v he
    ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), hn⟩
  simp only [Algebra.smul_def, map_mul, map_pow] at h hd
  have hj : v (algebraMap F L (p.coeff j)) ≠ 0 := left_ne_zero_of_mul (h ▸ hd)
  refine ⟨j - i, p.coeff i / p.coeff j, by omega, ?_⟩
  rw [map_div₀, map_div₀, eq_div_iff hj]
  apply mul_right_cancel₀ (pow_ne_zero i ((_root_.map_ne_zero v).mpr hx))
  rw [mul_comm _ (v (algebraMap F L (p.coeff j))), mul_assoc, ← pow_add,
    Nat.sub_add_cancel hij.le, h]

theorem scalar_unit (F : Type) [Field F] [Algebra F L] [Algebra.IsAlgebraic F L]
    (hv : ∀ (n : ℕ), 0 < n → ∀ b : F, ∃ c : F,
      v (algebraMap F L c) ^ n = v (algebraMap F L b))
    {x : L} (hx : x ≠ 0) : ∃ a : F, v (algebraMap F L a * x) = 1 := by
  obtain ⟨n, b, hn, hb⟩ := algebraic_value_pow v hx (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
  obtain ⟨c, hc⟩ := hv n hn b
  have he := (pow_left_inj₀ zero_le zero_le hn.ne').mp (hc.trans hb.symm)
  refine ⟨c⁻¹, ?_⟩
  rw [map_mul, map_inv₀, map_inv₀, he, inv_mul_cancel₀ ((_root_.map_ne_zero _).mpr hx)]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
