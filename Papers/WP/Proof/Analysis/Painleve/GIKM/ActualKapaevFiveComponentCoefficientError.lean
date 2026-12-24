import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentCoefficientBounds
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentSaddleChange

/-! The nonlinear coefficient gains a second saddle half phase when the multiplier changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open scoped NNReal Matrix.Norms.Elementwise

theorem exists_norm_kapaevFiveComponentNonlinearCoefficient_sub_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
      (u v w z : KapaevFiveComponentMatrixDensity ρ) {qw qz qd : ℝ≥0}
      (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) qw)
      (hz : ∀ i j, KapaevFiveComponentJumpBound (z i j) qz)
      (hd : ∀ i j, KapaevFiveComponentJumpBound ((w - z) i j) qd),
      (∀ i j, ((w - z) i j).1.1 = 0 ∧ ((w - z) i j).2 = 0) → ∀ i j,
      ‖kapaevFiveComponentCauchyCoefficient a ρ (mulKapaevFiveComponentJump u w hw i j) -
        kapaevFiveComponentCauchyCoefficient a ρ (mulKapaevFiveComponentJump v z hz i j)‖ ≤
        kapaevFiveComponentCoefficientBound h * (2 * (qw : ℝ) * ‖u - v‖) +
          A * Real.sqrt a * Real.exp (-(24 / 5 : ℝ) * saddleScale a) * (2 * (qd : ℝ) * ‖v‖) := by
  obtain ⟨A, hA, hABound⟩ := exists_norm_kapaevFiveComponentCauchyCoefficient_saddleOnly_le
  refine ⟨A, hA, ?_⟩
  intro a ρ h u v w z qw qz qd hw hz hd hSaddle i j
  let b := mulKapaevFiveComponentJump (u - v) w hw
  let s := mulKapaevFiveComponentJump v (w - z) hd
  have hD : mulKapaevFiveComponentJump u w hw - mulKapaevFiveComponentJump v z hz = b + s := by
    dsimp only [b, s]
    rw [mulKapaevFiveComponentJump_sub, mulKapaevFiveComponentJump_sub_right v w z hw hz hd]
    abel
  have hSd := mulKapaevFiveComponentJump_saddleOnly v (w - z) hd hSaddle i j
  have hForm : s i j = (((0, 0, 0), (s i j).1.2), 0) :=
    Prod.ext (Prod.ext hSd.1 rfl) hSd.2
  have hC : 0 ≤ kapaevFiveComponentCoefficientBound h := by
    unfold kapaevFiveComponentCoefficientBound
    positivity
  have hEntry (f : KapaevFiveComponentMatrixDensity ρ) : ‖f i j‖ ≤ ‖f‖ :=
    (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)
  have hB : ‖kapaevFiveComponentCauchyCoefficient a ρ (b i j)‖ ≤
       kapaevFiveComponentCoefficientBound h * (2 * (qw : ℝ) * ‖u - v‖) :=
    (norm_kapaevFiveComponentCauchyCoefficient_le h _).trans (mul_le_mul_of_nonneg_left
      ((hEntry b).trans (norm_mulKapaevFiveComponentJump_le (u - v) w hw)) hC)
  have hS : ‖kapaevFiveComponentCauchyCoefficient a ρ (s i j)‖ ≤
      A * Real.sqrt a * Real.exp (-(24 / 5 : ℝ) * saddleScale a) * (2 * (qd : ℝ) * ‖v‖) := by
    conv_lhs => rw [hForm]
    apply (hABound h ((s i j).1.2)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_snd_le (s i j).1).trans ((norm_fst_le (s i j)).trans
      ((hEntry s).trans (norm_mulKapaevFiveComponentJump_le v (w - z) hd)))
  have hEntryD := congrFun (congrFun hD i) j
  simp only [Pi.sub_apply, Pi.add_apply] at hEntryD
  rw [← kapaevFiveComponentCauchyCoefficient_sub h, hEntryD, kapaevFiveComponentCauchyCoefficient_add h]
  exact (norm_add_le _ _).trans (add_le_add hB hS)

end WP.Analysis.PainleveKapaevSaddleActual
