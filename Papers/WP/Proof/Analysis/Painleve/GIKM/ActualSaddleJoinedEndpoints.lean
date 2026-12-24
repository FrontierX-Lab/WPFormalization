import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleJoinedModeEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactModeNormalization

/-! The actual joined columns have the original normalized endpoint at infinity. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveSpectralConeActual
open PainleveInfinityActual PainleveLowerActual PainleveVerticalActual
open scoped Topology

/-- The two original physical arms join continuously to their corresponding interior rays. -/
theorem continuous_saddleJoinedPath {a Q θ R σ : ℝ} (hR : 0 ≤ R)
    (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) (hσ : σ = 1 ∨ σ = -1) :
    Continuous (saddleJoinedPath a Q θ R σ) := by
  have hA : Continuous (fun t : ℝ => saddleContour a (-σ * t)) :=
    (saddleContour_continuous a).comp (continuous_const.mul continuous_id)
  have hB : Continuous (fun t : ℝ => spectralConeRay (saddleJoinedRadius a Q R t) (σ * θ)) := by
    unfold spectralConeRay saddleJoinedRadius
    fun_prop
  unfold saddleJoinedPath
  apply hA.if_le hB continuous_id continuous_const
  intro t ht
  change t = Q at ht
  subst t
  rw [saddleJoinedRadius, sub_self, add_zero, Real.sq_sqrt hR]
  have hScaled := saddleContour_radial_join_scale hJoin a
  rcases hσ with rfl | rfl
  · simpa only [one_mul, neg_one_mul] using hScaled.1.symm
  · simpa only [neg_neg, one_mul, neg_one_mul] using hScaled.2.symm

/-- The actual ordered first columns have the unit and zero components at the joined endpoint. -/
theorem originalSaddleJoined_first_column_tendsto {a Q θ R σ : ℝ} (ha : 0 < a)
    (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0) (hφ : θ ∈ Ioo 0 (2 * Real.pi / 5))
    (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun t : ℝ => originalSaddleJoinedMatrix a Q θ R σ t 0 0) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => originalSaddleJoinedMatrix a Q θ R σ t 1 0) atTop (𝓝 0) := by
  let X := -6 * (a : ℂ) ^ 2
  let F := if σ = 1 then actualEntireMatrix 0 X else actualLowerEntireMatrix 0 X
  let Z := saddleJoinedPath a Q θ R σ
  let U (t : ℝ) := Real.sqrt a * (Real.sqrt R + (t - Q))
  have hLp : Tendsto (fun t : ℝ => Real.sqrt R + (t - Q)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b - Real.sqrt R + Q)] with t ht
    linarith
  have hU : Tendsto U atTop atTop := hLp.const_mul_atTop (Real.sqrt_pos.mpr ha)
  have hNorm : Tendsto (fun t => actualSaddleSpectralModeFrameInv 0 a (Z t) * F (Z t) *
      phaseDiagonal (-kapaevG a (Z t))) atTop (𝓝 1) := by
    have hOriginal := tendsto_actualSaddleExactModes_normalization 0 hx hφ
    let b : Bool := decide (σ = 1)
    have h := (hOriginal b).comp hU
    apply h.congr'
    filter_upwards [eventually_gt_atTop Q] with t ht
    have hRt : U t ^ 2 = saddleJoinedRadius a Q R t := by
      rw [show U t = Real.sqrt a * (Real.sqrt R + (t - Q)) from rfl, mul_pow,
        Real.sq_sqrt ha.le, saddleJoinedRadius]
    have hRay : Z t = spectralConeRay (U t ^ 2) (σ * θ) := by
      rw [hRt]
      exact ite_eq_right ht.not_ge
    have hDir : (if b then θ else -θ) = σ * θ := by
      rcases hσ with hσ' | hσ'
      · simp [b, hσ']
      · have hn : σ ≠ 1 := by rw [hσ']; norm_num
        simp [if_neg hn, b, hσ', show (-1 : ℝ) ≠ 1 by norm_num]
    have hF : (if b then actualEntireMatrix 0 X else actualLowerEntireMatrix 0 X) = F := by
      by_cases hSig : σ = 1 <;> simp [b, F, hSig]
    change actualSaddleSpectralModeFrameInv 0 a (spectralConeRay (U t ^ 2) (if b then θ else -θ)) *
      (if b then actualEntireMatrix 0 X else actualLowerEntireMatrix 0 X)
        (spectralConeRay (U t ^ 2) (if b then θ else -θ)) *
      phaseDiagonal (-kapaevG a (spectralConeRay (U t ^ 2) (if b then θ else -θ))) = _
    rw [hDir, hF, ← hRay]
  have hEntry (i : Fin 2) : Tendsto (fun t => originalSaddleJoinedMatrix a Q θ R σ t i 0)
      atTop (𝓝 ((1 : Mat2) i 0)) := by
    have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hNorm i) 0
    apply h.congr
    intro t
    simp [originalSaddleJoinedMatrix, X, F, Z, phaseDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, mul_comm]
  exact ⟨by simpa using hEntry 0, by simpa using hEntry 1⟩

end WP.Analysis.PainleveKapaevSaddleActual
