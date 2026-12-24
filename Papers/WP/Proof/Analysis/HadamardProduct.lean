import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! Unconditional genus-zero products from absolutely summable reciprocal roots. -/
noncomputable section
namespace WP.Analysis
open Filter
open scoped Topology

/-- The actual unconditional genus-zero product for a sequence of roots. -/
def genusZeroProduct (roots : ℕ → ℂ) (z : ℂ) : ℂ := ∏' n, (1 - z / roots n)

theorem genusZeroProduct_multipliable (roots : ℕ → ℂ)
    (hsum : Summable (fun n => ‖roots n‖⁻¹)) (z : ℂ) :
    Multipliable (fun n => (1 - z / roots n)) := by
  apply multipliable_one_sub_of_summable
  simpa only [norm_div, div_eq_mul_inv, norm_mul, norm_inv] using hsum.mul_left ‖z‖

theorem genusZeroProduct_hasProd (roots : ℕ → ℂ)
    (hsum : Summable (fun n => ‖roots n‖⁻¹)) (z : ℂ) :
    HasProd (fun n => (1 - z / roots n)) (genusZeroProduct roots z) :=
  (genusZeroProduct_multipliable roots hsum z).hasProd

/-- The original factors converge uniformly on every compact subset, including
compact sets containing zeros of the product. -/
theorem genusZeroProduct_hasProdUniformlyOn (roots : ℕ → ℂ)
    (hsum : Summable (fun n => ‖roots n‖⁻¹)) (K : Set ℂ) (hK : IsCompact K) :
    HasProdUniformlyOn (fun n z => (1 - z / roots n)) (genusZeroProduct roots) K := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  have h := (hsum.mul_left R).hasProdUniformlyOn_one_add hK
    (f := fun n z => -(z / roots n))
    (Filter.Eventually.of_forall (fun (n : ℕ) (z : ℂ) (hz : z ∈ K) => by
      simpa only [norm_neg, norm_div, div_eq_mul_inv, norm_mul, norm_inv] using
        mul_le_mul_of_nonneg_right (hRK z hz) (inv_nonneg.mpr (norm_nonneg (roots n)))))
    (fun n => by fun_prop)
  convert! h using 1

/-- Local uniform convergence makes the genus-zero product entire. -/
theorem genusZeroProduct_differentiable (roots : ℕ → ℂ)
    (hsum : Summable (fun n => ‖roots n‖⁻¹)) :
    Differentiable ℂ (genusZeroProduct roots) := by
  have hloc : HasProdLocallyUniformlyOn (fun n z => (1 - z / roots n))
      (genusZeroProduct roots) Set.univ :=
    hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
      (fun K _ hK => genusZeroProduct_hasProdUniformlyOn roots hsum K hK)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc
  apply differentiableOn_univ.mp
  apply hloc.differentiableOn _ isOpen_univ
  exact Filter.Eventually.of_forall (fun s => by fun_prop)

@[simp] theorem genusZeroProduct_zero (roots : ℕ → ℂ) : genusZeroProduct roots 0 = 1 := by
  simp [genusZeroProduct]

/-- Absolute convergence rules out spurious zeros of the product. -/
theorem genusZeroProduct_ne_zero (roots : ℕ → ℂ)
    (hsum : Summable (fun n => ‖roots n‖⁻¹)) (z : ℂ)
    (hz : ∀ n, 1 - z / roots n ≠ 0) : genusZeroProduct roots z ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun n => -(z / roots n))
    (by simpa only [← sub_eq_add_neg] using hz)
  simpa only [norm_neg, norm_div, div_eq_mul_inv, norm_mul, norm_inv] using hsum.mul_left ‖z‖

/-- The zero set is exactly the supplied nonzero roots, independently of the
ordering of the sequence. -/
theorem genusZeroProduct_eq_zero_iff (roots : ℕ → ℂ) (hne : ∀ n, roots n ≠ 0)
    (hsum : Summable (fun n => ‖roots n‖⁻¹)) (z : ℂ) :
    genusZeroProduct roots z = 0 ↔ ∃ n, z = roots n := by
  constructor
  · intro hz
    by_contra hn
    apply genusZeroProduct_ne_zero roots hsum z _ hz
    intro n h
    have heq : z / roots n = 1 := (sub_eq_zero.mp h).symm
    have hroot : z = roots n := (div_eq_one_iff_eq (hne n)).mp heq
    exact hn ⟨n, hroot⟩
  · rintro ⟨n, rfl⟩
    apply tprod_of_exists_eq_zero
    exact ⟨n, by simp [hne n]⟩

end WP.Analysis
