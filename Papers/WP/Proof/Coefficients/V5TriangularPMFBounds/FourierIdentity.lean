import Papers.WP.Proof.Statements.V5.CoefficientsWindows.TriangularLocalLimit

/-! The two double series in (F.6) for every probability law on the naturals. -/

namespace WP.Task2.CoefficientsWindows

open scoped ComplexConjugate
open WP.V5.CoefficientsVolume.TriangularPMF

private theorem characteristic_term (p : PMF ℕ) (θ : ℝ) (j : ℕ) :
    ‖(atomMass p j : ℂ) * Complex.exp (Complex.I * θ * j)‖ = atomMass p j := by
  have h : Complex.I * (θ : ℂ) * j = ((θ * j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (atom_nonneg p j)]

private noncomputable def term (p : PMF ℕ) (θ : ℝ) (j : ℕ) : ℂ :=
  (atomMass p j : ℂ) * Complex.exp (Complex.I * θ * j)

private theorem term_norm_sum (p : PMF ℕ) (θ : ℝ) :
    Summable (fun j => ‖term p θ j‖) := by
  apply (atom_hasSum_one p).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
  exact fun j => (characteristic_term p θ j).le

private theorem pair_re (p : PMF ℕ) (θ : ℝ) (j k : ℕ) :
    (term p θ j * conj (term p θ k)).re =
      atomMass p j * atomMass p k * Real.cos (((j : ℝ) - k) * θ) := by
  have he : term p θ j * conj (term p θ k) = ((atomMass p j * atomMass p k : ℝ) : ℂ) *
      Complex.exp (((((j : ℝ) - k) * θ : ℝ) : ℂ) * Complex.I) := by
    unfold term
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem square_sum (a : ℕ → ℂ) (z : ℂ) (ha : HasSum a z)
    (hn : Summable (fun j => ‖a j‖)) :
    HasSum (fun x : ℕ × ℕ => (a x.1 * conj (a x.2)).re) (‖z‖ ^ 2) := by
  have hc : HasSum (fun j => conj (a j)) (conj z) := Complex.hasSum_conj'.mpr ha
  have hnc : Summable (fun j => ‖conj (a j)‖) := by simpa using hn
  have hm : Summable (fun x : ℕ × ℕ => a x.1 * conj (a x.2)) :=
    summable_mul_of_summable_norm (f := a) (g := fun j => conj (a j)) hn hnc
  have sq := Complex.hasSum_re (ha.mul hc hm)
  rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm] at sq
  exact sq

private theorem difference_pair (a : ℕ → ℝ) (c : ℕ × ℕ → ℝ) (v : ℝ)
    (ha : HasSum a 1) (hp : 0 ≤ a)
    (h : HasSum (fun x : ℕ × ℕ => a x.1 * a x.2 * c x) v) :
    HasSum (fun x : ℕ × ℕ => a x.1 * a x.2 * (1 - c x)) (1 - v) := by
  have total := ha.mul ha (ha.summable.mul_of_nonneg ha.summable hp hp)
  simp only [mul_sub, mul_one]
  rw [one_mul] at total
  exact total.sub h

/-- The Fourier double sum and its deficit form, including absolute convergence. -/
theorem law_fourier_pair_identities (p : PMF ℕ) (θ : ℝ) :
    HasSum (fun x : ℕ × ℕ => atomMass p x.1 * atomMass p x.2 *
      Real.cos (((x.1 : ℝ) - x.2) * θ)) (‖lawCharacteristic p θ‖ ^ 2) ∧
    HasSum (fun x : ℕ × ℕ => atomMass p x.1 * atomMass p x.2 *
      (1 - Real.cos (((x.1 : ℝ) - x.2) * θ))) (1 - ‖lawCharacteristic p θ‖ ^ 2) ∧
    ‖lawCharacteristic p θ‖ ^ 2 ≤ 1 - 2 * atomMass p 0 * atomMass p 1 * (1 - Real.cos θ) := by
  have hn := term_norm_sum p θ
  have ha : HasSum (term p θ) (lawCharacteristic p θ) := hn.of_norm.hasSum
  have sq := square_sum (term p θ) _ ha hn
  simp only [pair_re] at sq
  refine ⟨sq, ?_, two_atom_fourier_contraction p θ⟩
  exact difference_pair (atomMass p) (fun x => Real.cos (((x.1 : ℝ) - x.2) * θ))
    _ (atom_hasSum_one p) (atom_nonneg p) sq

end WP.Task2.CoefficientsWindows
