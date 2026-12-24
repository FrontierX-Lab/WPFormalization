import Papers.WP.Proof.Analysis.V5CriticalCommonArcs

noncomputable section
namespace WP.Analysis.V5
open Set

lemma actual_marked_compact_gaussian (P : PsiTheory) :
    ∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      ∃ c : ℝ, 0 < c ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p →
        ∀ x ∈ Icc a b, ∀ θ : ℝ, |θ| ≤ Real.pi →
          actualMarkedCircleRatio P g p x θ ≤ Real.exp (-c*(complexity g p:ℝ)*θ^2) := by
  intro a b ha hab hbx
  obtain ⟨B,K,hB,_hK,hpars⟩ := PositiveConvolution.compact_parameter_upper_bounds P b
    (ha.le.trans hab) hbx
  let κ : ℝ := 2/(B^2*Real.pi^2)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ*a,mul_pos hκ ha,?_⟩
  intro g p hp hs x hx θ hθ
  have hxi : x ∈ Ioo (0:ℝ) xCritical := ⟨ha.trans_le hx.1,hx.2.trans_lt hbx⟩
  have hbound := marked_generating_gaussian_point_bound P g p hp hs x B hxi hB
    (hpars x ⟨hxi.1.le,hx.2⟩).1 θ hθ
  apply hbound.trans
  apply Real.exp_le_exp.mpr
  dsimp [κ]
  have he := mul_le_mul_of_nonneg_left hx.1
    (mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) (complexity g p)))
  have he' := mul_le_mul_of_nonneg_right he (sq_nonneg θ)
  dsimp [κ] at he'
  nlinarith

lemma actual_marked_origin_gaussian (P : PsiTheory) :
    ∃ η c : ℝ, 0 < η ∧ η < xCritical ∧ 0 < c ∧
      ∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ x ∈ Ioo (0:ℝ) η,
        ∀ θ : ℝ, |θ| ≤ Real.pi →
          actualMarkedCircleRatio P g p x θ ≤ Real.exp (-c*(complexity g p:ℝ)*x*θ^2) := by
  let η : ℝ := xCritical/2
  have hη : 0 < η := half_pos xCritical_pos_parameter
  have hηx : η < xCritical := half_lt_self xCritical_pos_parameter
  obtain ⟨B,K,hB,_hK,hpars⟩ := PositiveConvolution.compact_parameter_upper_bounds P η hη.le hηx
  refine ⟨η,2/(B^2*Real.pi^2),hη,hηx,by positivity,?_⟩
  intro g p hp hs x hx θ hθ
  have hxi : x ∈ Ioo (0:ℝ) xCritical := ⟨hx.1,hx.2.trans hηx⟩
  have hbound := marked_generating_gaussian_point_bound P g p hp hs x B hxi hB
    (hpars x ⟨hx.1.le,hx.2.le⟩).1 θ hθ
  simpa only [actualMarkedCircleRatio,neg_mul] using hbound

end WP.Analysis.V5
