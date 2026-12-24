import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.NativeMoments

/-! The original area-root decoration law has an exponential tail for the
actual number of black children. The bias and root marks are kept in `q`. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot CyclicReroot RedSlots CutRootComparison

/-- The actual native `q` has a finite exponential moment in its black
child count, before choosing or size-biasing the infinite child. -/
theorem native_rootDecoration_exponential_moment : ∃ δ : ℝ, 0 < δ ∧
    (∫⁻ d : RootDecoration, ENNReal.ofReal (Real.exp (δ * (blackPorts d.1 : ℝ)))
      ∂rootDecorationQ) ≠ ∞ := by
  obtain ⟨δ, hδ, hsum⟩ := original_offspring_exponential_moment
  let F (K : ℕ) := ENNReal.ofReal (Real.exp (δ * (K : ℝ)))
  refine ⟨δ, hδ, actual_marked_degree_moment_ne_top F ?_⟩
  have hShift (k : ℕ) : F (k + 1) = ENNReal.ofReal (Real.exp δ) * F k := by
    dsimp only [F]
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [cutRoot_degree_lintegral]
  simp_rw [hShift, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum

/-- Exponential tail for `K` on the actual `q` in the area-root paragraph
of Appendix Y. The bound is uniform over all count thresholds. -/
theorem native_rootDecoration_exponential_tail : ∃ δ : ℝ, 0 < δ ∧
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ m : ℕ,
      rootDecorationQ {d | m ≤ blackPorts d.1} ≤ C * ENNReal.ofReal (Real.exp (-δ * (m : ℝ))) := by
  obtain ⟨δ, hδ, hMoment⟩ := native_rootDecoration_exponential_moment
  let F (d : RootDecoration) := ENNReal.ofReal (Real.exp (δ * (blackPorts d.1 : ℝ)))
  have hF : Measurable F := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    change Measurable (fun _ : Coordinates p.shape × PatchRootMark p =>
      ENNReal.ofReal (Real.exp (δ * (blackPorts p : ℝ))))
    exact measurable_const
  refine ⟨δ, hδ, ∫⁻ d, F d ∂rootDecorationQ, hMoment, ?_⟩
  intro m
  let b := ENNReal.ofReal (Real.exp (δ * (m : ℝ)))
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hm : {d : RootDecoration | m ≤ blackPorts d.1} ⊆ {d | b ≤ F d} := by
    intro d hd
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hδ.le))
  have hInv : b⁻¹ = ENNReal.ofReal (Real.exp (-δ * (m : ℝ))) := by
    rw [show -δ * (m : ℝ) = -(δ * (m : ℝ)) from neg_mul .., Real.exp_neg]
    exact (ENNReal.ofReal_inv_of_pos (Real.exp_pos _)).symm
  exact (measure_mono hm).trans ((meas_ge_le_lintegral_div hF.aemeasurable hb
    ENNReal.ofReal_ne_top).trans_eq (by rw [div_eq_mul_inv, hInv]))

end WP.V5.Brownian.BC.OrdinaryOffspring
