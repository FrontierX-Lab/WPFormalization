import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.LossTails
import Papers.WP.Proof.HigherOrder.MajorantLifting

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open WP.HigherOrder WP.Majorant PowerSeries

def psPositive (f : PowerSeries ℝ) : Prop := ∀ n, 0 ≤ PowerSeries.coeff n f
def psLe (f g : PowerSeries ℝ) : Prop := ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g

theorem psPositive_C (b : ℝ) (hb : 0 ≤ b) : psPositive (C b) := by
  intro n
  simp only [PowerSeries.coeff_C]
  split_ifs <;> positivity
theorem psPositive_one : psPositive (1 : PowerSeries ℝ) := psPositive_C 1 zero_le_one
theorem psPositive_X : psPositive (PowerSeries.X : PowerSeries ℝ) := by
  intro n
  simp only [PowerSeries.coeff_X]
  split_ifs <;> positivity
theorem psPositive_add {f g} (hf : psPositive f) (hg : psPositive g) : psPositive (f+g) :=
  fun n => by simpa only [map_add] using add_nonneg (hf n) (hg n)
theorem psPositive_mul {f g} (hf : psPositive f) (hg : psPositive g) : psPositive (f*g) :=
  WP.HigherOrder.coeff_mul_nonneg hf hg
theorem psPositive_pow {f} (hf : psPositive f) (n : ℕ) : psPositive (f^n) :=
  WP.HigherOrder.coeff_pow_nonneg hf n
theorem psLe_refl (f) : psLe f f := fun _ => le_rfl
theorem psLe_add {f g F G} (hf : psLe f F) (hg : psLe g G) : psLe (f+g) (F+G) :=
  fun n => by simpa only [map_add] using add_le_add (hf n) (hg n)
theorem psLe_mul {f g F G} (hf0 : psPositive f) (hg0 : psPositive g)
    (hf : psLe f F) (hg : psLe g G) : psLe (f*g) (F*G) :=
  WP.HigherOrder.coeff_mul_mono hf0 hg0 hf hg
theorem psLe_pow {f F} (hf0 : psPositive f) (hf : psLe f F) (n : ℕ) : psLe (f^n) (F^n) := by
  induction n with
  | zero => exact psLe_refl _
  | succ n ih => simpa only [pow_succ] using psLe_mul (psPositive_pow hf0 n) hf0 ih hf
theorem psLe_C {b B : ℝ} (h : b ≤ B) : psLe (C b) (C B) := by
  intro n
  simp only [PowerSeries.coeff_C]
  split_ifs <;> linarith

theorem psLe_geometric_inverse {Q R : PowerSeries ℝ} (hQ : psPositive Q) (hR : psPositive R)
    (hQ0 : constantCoeff Q=0) (hR0 : constantCoeff R=0) (hle : psLe Q R) :
    psLe ((1-Q)⁻¹) ((1-R)⁻¹) := by
  have hI := geometric_inverse_nonnegative Q hQ0 hQ
  have hJ := geometric_inverse_nonnegative R hR0 hR
  have hdiff : psPositive (R-Q) := fun n => by simpa only [map_sub,sub_nonneg] using hle n
  have he : (1-R)⁻¹-(1-Q)⁻¹=(1-R)⁻¹*(R-Q)*(1-Q)⁻¹ := by
    have hi := PowerSeries.mul_inv_cancel (1-Q) (by simp [hQ0])
    have hj := PowerSeries.inv_mul_cancel (1-R) (by simp [hR0])
    linear_combination (1-Q)⁻¹*hj-(1-R)⁻¹*hi
  have hp := psPositive_mul (psPositive_mul hJ hdiff) hI
  intro n
  have hh := hp n
  rw [← he,map_sub] at hh
  linarith

theorem psLe_one_of_unit {f : PowerSeries ℝ} (hf : psPositive f) (hf0 : constantCoeff f=1) :
    psLe 1 f := by
  intro n
  by_cases hn : n=0
  · subst n
    simp only [PowerSeries.coeff_zero_eq_constantCoeff,map_one,hf0,le_refl]
  · simpa only [PowerSeries.coeff_one,ite_eq_right hn] using hf n

theorem substitutionCoeff_ofReal (f : MvPowerSeries (Option (Fin 4)) ℝ)
    (hf : ∀ α, 0 ≤ MvPowerSeries.coeff α f) (U : Fin 4 → PowerSeries ℝ)
    (hU : ∀ i n, 0 ≤ PowerSeries.coeff n (U i)) (j : ℕ) :
    ENNReal.ofReal (WP.substitutionCoeff f U j) = WP.substitutionCoeff (WP.positiveLift f)
      (fun i => PowerSeries.mk (fun n => ENNReal.ofReal (PowerSeries.coeff n (U i)))) j := by
  have hreal := substitutionCoeff_map NNReal.toRealHom (nnPhi f hf) (fun i => nnSeries (U i) (hU i)) j
  simp only [nnPhi_real,nnSeries_real] at hreal
  rw [← hreal]
  have hext := substitutionCoeff_map ENNReal.ofNNRealHom (nnPhi f hf) (fun i => nnSeries (U i) (hU i)) j
  simp only [nnPhi_extended,nnSeries_extended] at hext
  rw [← hext]
  exact ENNReal.ofReal_coe_nnreal

theorem real_subsolution_domination (Φ : Fin 4 → MvPowerSeries (Option (Fin 4)) ℝ)
    (hΦ : ∀ i α, 0 ≤ MvPowerSeries.coeff α (Φ i))
    (htri : ∀ i l : Fin 4, i.val ≤ l.val → MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i)=0)
    (U V : Fin 4 → PowerSeries ℝ) (hU0 : WP.zeroConstant U) (hV0 : WP.zeroConstant V)
    (hU : WP.formalFixedPoint Φ U) (hVpos : ∀ i n, 0 ≤ PowerSeries.coeff n (V i))
    (hV : ∀ i j, 1 ≤ j → PowerSeries.coeff j (V i) ≤ WP.substitutionCoeff (Φ i) V j) :
    ∀ i j, PowerSeries.coeff j (V i) ≤ PowerSeries.coeff j (U i) := by
  have hUp : ∀ i j, 0 ≤ PowerSeries.coeff j (U i) := fun i j =>
    fixedPoint_nonnegative Φ hΦ htri U hU0 hU j i
  have hdom := extended_domination Φ hΦ htri U hU0 hU
    (fun i n => ENNReal.ofReal (PowerSeries.coeff n (V i)))
    (fun i => by simp only [hV0 i,ENNReal.ofReal_zero]) (by
      intro i j hj
      rw [← substitutionCoeff_ofReal (Φ i) (hΦ i) V hVpos j]
      exact ENNReal.ofReal_le_ofReal (hV i j hj))
  intro i j
  exact (ENNReal.ofReal_le_ofReal_iff (hUp i j)).1 (hdom j i)

end WP.V5.PolynomialCertificate.Completion
