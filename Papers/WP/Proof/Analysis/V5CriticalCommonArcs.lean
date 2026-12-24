import Papers.WP.Proof.Analysis.V5CriticalPowerEnvelope
import Papers.WP.Proof.Volumes.CriticalArcFourier
import Papers.WP.Proof.Volumes.PointMassOuter
import Papers.WP.Proof.Volumes.MarkedFourierBounds

noncomputable section
namespace WP.Analysis.V5
open Set

def actualPlanarCircleRatio (P : PsiTheory) (x θ : ℝ) : ℝ :=
  ‖universalV P ((x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))/universalV P (x:ℂ)‖

def actualMarkedCircleRatio (P : PsiTheory) (g p : ℕ) (x θ : ℝ) : ℝ :=
  ‖iteratedDeriv p (Phi P g) ((x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))/
    iteratedDeriv p (Phi P g) (x:ℂ)‖

lemma critical_fourier_common_arcs (P : PsiTheory) :
    ∃ δ ε₀ C : ℝ, 0 < δ ∧ δ < Real.pi ∧ 0 < ε₀ ∧ ε₀ < 1/2 ∧ 0 < C ∧
      C*Real.sqrt ε₀ < 1 ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ θ : ℝ, |θ| ≤ δ →
        actualPlanarCircleRatio P (xCritical*(1-ε)) θ ≤
          Real.rpow (1+θ^2/(4*ε^2)) (-1/8:ℝ)) ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
        actualPlanarCircleRatio P (xCritical*(1-ε)) θ ≤ C*Real.sqrt ε) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p → 16 ≤ complexity g p →
        ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ t : ℝ,
          |ε*t/Real.sqrt (complexity g p:ℝ)| ≤ δ →
          actualMarkedCircleRatio P g p (xCritical*(1-ε))
            (ε*t/Real.sqrt (complexity g p:ℝ)) ≤ Real.rpow (1+t^2/64) (-2:ℝ)) := by
  obtain ⟨δA,εA,hδA,hεA,hArc⟩ := universalV_critical_small_arc_bound P
  let δ : ℝ := min δA (Real.pi/2)
  have hδ : 0 < δ := lt_min hδA (half_pos Real.pi_pos)
  have hδA' : δ ≤ δA := min_le_left _ _
  have hδπ : δ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  obtain ⟨C,εO,hC,hεO,hεOh,hOut⟩ := PositiveConvolution.universalV_outer_relative_bound P δ hδ
  let ebase : ℝ := min εA (min εO (min (1/(4*C^2)) (1/2)))
  let ε₀ : ℝ := ebase/2
  have hebase : 0 < ebase := by dsimp [ebase]; positivity
  have hε₀ : 0 < ε₀ := half_pos hebase
  have hεA' : ε₀ < εA := (half_lt_self hebase).trans_le (min_le_left _ _)
  have hεO' : ε₀ < εO := (half_lt_self hebase).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεhalf : ε₀ < 1/2 := (half_lt_self hebase).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεC : ε₀ ≤ 1/(4*C^2) := (half_le_self hebase.le).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hq : C*Real.sqrt ε₀ < 1 := by
    have he := (le_div_iff₀ (by positivity : (0:ℝ) < 4*C^2)).mp hεC
    have hs : (C*Real.sqrt ε₀)^2 = C^2*ε₀ := by rw [mul_pow,Real.sq_sqrt hε₀.le]
    nlinarith [mul_pos hC (Real.sqrt_pos.mpr hε₀)]
  have hsmall (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) ε₀) (θ : ℝ) (hθ : |θ| ≤ δ) :
      actualPlanarCircleRatio P (xCritical*(1-ε)) θ ≤ Real.rpow (1+θ^2/(4*ε^2)) (-1/8:ℝ) := by
    simpa only [actualPlanarCircleRatio,criticalRayPoint] using
      hArc ε ⟨hε.1,hε.2.trans_lt hεA'⟩ θ (hθ.trans hδA')
  refine ⟨δ,ε₀,C,hδ,hδπ,hε₀,hεhalf,hC,hq,hsmall,?_,?_⟩
  · intro ε hε θ hδθ hθ
    exact hOut ε ⟨hε.1,hε.2.trans_lt hεO'⟩ θ (abs_le.mp hθ) hδθ
  · intro g p hp hs hh ε hε t hθ
    let x : ℝ := xCritical*(1-ε)
    have hx : x ∈ Ioo (0:ℝ) xCritical := by
      constructor
      · dsimp [x]
        exact mul_pos xCritical_pos_parameter (by linarith [hε.2.trans_lt hεhalf])
      · dsimp [x]
        nlinarith [mul_pos xCritical_pos_parameter hε.1]
    have hz : ‖(x:ℂ)*Complex.exp (((ε*t/Real.sqrt (complexity g p:ℝ):ℝ):ℂ)*Complex.I)‖ = x := by
      rw [norm_mul,Complex.norm_of_nonneg hx.1.le,Complex.norm_exp_ofReal_mul_I,mul_one]
    have hd := marked_generating_circle_domination P g p hp hs x hx _ hz
    calc
      _ ≤ (actualPlanarCircleRatio P x (ε*t/Real.sqrt (complexity g p:ℝ)))^(complexity g p) := hd
      _ ≤ (Real.rpow (1+(ε*t/Real.sqrt (complexity g p:ℝ))^2/(4*ε^2)) (-1/8:ℝ))^(complexity g p) :=
        pow_le_pow_left₀ (norm_nonneg _) (hsmall ε hε _ hθ) _
      _ = Real.rpow (1+t^2/(4*(complexity g p:ℝ))) (-(complexity g p:ℝ)/8) :=
        critical_rescaled_arc_power ε t (complexity g p) hε.1 (by omega)
      _ ≤ _ := critical_power_envelope _ hh t

end WP.Analysis.V5
