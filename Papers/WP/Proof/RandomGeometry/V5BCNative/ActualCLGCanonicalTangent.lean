import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCLGLifetimeCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGOriginalLifetimePair

/-! The original tangent lemma on the actual normalized finite snake and
the actual two-sided BES(3) proper plane. The classical lifetime density
and ordinary three-dimensional transience are the explicit inputs. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1100000

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Brownian WP.V5.Brownian.TangentCoding WP.V5.MeasuredGeometry
open WP.V5.Local.Statements WP.V5.Brownian.AnalyticClosure

/-- The proper plane law with the original independent BES(3)
lifetimes and the original continuous Gaussian label kernel. -/
def originalCLGPlaneLaw (hEscape : ClassicalRadialWienerEscapes) :
    ProbabilityMeasure NonnegativeProperPlanePaths :=
  (exists_originalPlaneSnakeProperLaw hEscape).choose

theorem originalCLGPlaneLaw_map (hEscape : ClassicalRadialWienerEscapes) :
    (originalCLGPlaneLaw hEscape).toMeasure.map (fun p => p.val.val) =
      (planeSnakeLifetimeLabelLaw (originalPlaneTransientLifetimeLaw hEscape)).toMeasure.map
        (fun p => (p.1.val.val,p.2)) :=
  (exists_originalPlaneSnakeProperLaw hEscape).choose_spec

/-- The original two-window tangent comparison on one canonical
Brownian plane law, with the same law for every radius and error budget. -/
theorem actual_CLG_canonical_lifetime_source
    (hEscape : ClassicalRadialWienerEscapes)
    (hDensity : ClassicalCLGLifetimeTripletDensity hEscape) :
    ∀ (r : ℝ≥0), 0 < r → ∀ ε : ℝ≥0, 0 < ε →
      ∃ Λ₀ : ℝ≥0, 0 < Λ₀ ∧ ∀ (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)), Λ₀ ≤ Λ →
        CLGLocalizedPathPair normalizedFiniteSnakeLaw.toMeasure
          (originalCLGPlaneLaw hEscape).toMeasure r Λ hΛ ε := by
  let ν := originalPlaneTransientLifetimeLaw hEscape
  let _ : StandardBorelSpace PlaneSnakeTransientLifetime := planeTransientLifetime_standardBorel
  let μP := originalCLGPlaneLaw hEscape
  have hμP := originalCLGPlaneLaw_map hEscape
  intro r hr ε hε
  let δ : ℝ := min ((ε:ℝ)/2) (1/4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : δ ≤ (ε:ℝ)/2 := min_le_left _ _
  obtain ⟨A,hA,hLowAll⟩ := planeThreeLowAncestorEvent_high_probability (10*(r:ℝ)) δ hδ hδ₁.le
  have hLow : 1-(ε:ℝ)/2 ≤ (planeSnakeLifetimeLabelLaw ν).toMeasure.real
      (planeThreeLowAncestorEvent A (10*(r:ℝ))) := by
    exact (sub_le_sub_left hδε 1).trans (hLowAll ν).le
  obtain ⟨a,ha,T₀,h₀,hLife⟩ :=
    actual_clg_high_lifetime_pair hEscape hDensity ((A:ℝ)^4) δ hδ hδ₁
  obtain ⟨N,hN⟩ := exists_nat_ge T₀
  refine ⟨(N:ℝ≥0)+1,by positivity,?_⟩
  intro Λ hΛ hΛ₀
  have hSize : (N:ℝ)+1 ≤ (Λ:ℝ) := by exact_mod_cast hΛ₀
  have hOne : 1 ≤ (Λ:ℝ) := (by linarith [Nat.cast_nonneg (α := ℝ) N] : 1 ≤ (N:ℝ)+1).trans hSize
  have hPow : (Λ:ℝ) ≤ (Λ:ℝ)^4 := by
    calc
      (Λ:ℝ) ≤ (Λ:ℝ)*(Λ:ℝ)^3 := le_mul_of_one_le_right hΛ.le (one_le_pow₀ hOne)
      _ = (Λ:ℝ)^4 := by ring
  have hLong : T₀ ≤ (Λ:ℝ)^4 := hN.trans ((by linarith : (N:ℝ) ≤ Λ).trans hPow)
  let T := (Λ:ℝ)^4
  have hT : a+a < T := h₀.trans_le hLong
  obtain ⟨Q,hQ₁,hQ₂,F,hF,hMass,hEvent⟩ := hLife Λ hΛ hLong
  let _ : Nonempty (C(ℝ,ℝ) × PlaneSnakeTransientLifetime) := by
    have hs : (univ : Set (C(ℝ,ℝ) × PlaneSnakeTransientLifetime)).Nonempty :=
      nonempty_iff_ne_empty.mpr fun he => by
        have h : Q.toMeasure univ = 1 := measure_univ
        rw [he,measure_empty] at h
        exact zero_ne_one h
    obtain ⟨x,_⟩ := hs
    exact ⟨x⟩
  exact actual_CLGLocalizedPathPair_of_high_lifetime_event r Λ ε hr hΛ ha.le
    (show a < T-a by linarith) (show T-a ≤ T by linarith)
    (show a ≤ T/2 by linarith) (show T/2 ≤ T-a by linarith)
    Q.toMeasure Prod.fst Prod.snd measurable_fst measurable_snd hQ₁ ν hQ₂ μP hμP
    A hA hLow F hF ((sub_le_sub_left hδε 1).trans hMass) hEvent

/-- Equation (Y.14) on the original normalized sphere and canonical
proper plane. The coupling preserves the entire measured ball. -/
theorem actual_measured_Y14_on_canonical_snakes
    (hEscape : ClassicalRadialWienerEscapes)
    (hDensity : ClassicalCLGLifetimeTripletDensity hEscape) :
    ∀ (r : ℝ≥0), 0 < r → ∀ (ε : ℝ≥0), 0 < ε →
      ∃ Λ₀ : ℝ≥0, 0 < Λ₀ ∧ ∀ (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)), Λ₀ ≤ Λ →
        ∃ Q : Measure (ProperGHP × ProperGHP), IsProbabilityMeasure Q ∧
          Q.map Prod.fst = normalizedFiniteSnakeLaw.toMeasure.map
            (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) ∧
          Q.map Prod.snd = (originalCLGPlaneLaw hEscape).toMeasure.map
            (fun w => toProperGHP (labelledPlane w.val)) ∧
          1 - (ε : ℝ≥0∞) ≤ Q {xy | measuredBall xy.1 r = measuredBall xy.2 r} :=
  actual_measured_brownian_tangent_of_CLG_source normalizedFiniteSnakeLaw
    (originalCLGPlaneLaw hEscape) (actual_CLG_canonical_lifetime_source hEscape hDensity)

/-- Translate the published large-duration scaling to the precise
small intermediate WP radius parameter of Theorem 21.1. -/
theorem actual_CLG_canonical_intermediate_scale
    (hEscape : ClassicalRadialWienerEscapes)
    (hDensity : ClassicalCLGLifetimeTripletDensity hEscape) :
    ∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
      ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
        let tangentScale := ((r : ℝ) / α * cWP).toNNReal
        let hTangent : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
          (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
        CLGLocalizedPathPair normalizedFiniteSnakeLaw.toMeasure
          (originalCLGPlaneLaw hEscape).toMeasure r tangentScale hTangent ε := by
  intro r hr ε hε
  obtain ⟨Λ₀,hΛ₀,hBig⟩ := actual_CLG_canonical_lifetime_source hEscape hDensity r hr ε hε
  have hrReal : 0 < (r:ℝ) := by exact_mod_cast hr
  have hΛReal : 0 < (Λ₀:ℝ) := by exact_mod_cast hΛ₀
  have hPos : 0 < (r:ℝ)*cWP/(Λ₀:ℝ) := div_pos (mul_pos hrReal actual_cWP_pos) hΛReal
  let τ := ((r:ℝ)*cWP/(Λ₀:ℝ)).toNNReal
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hPos
  refine ⟨τ,hτ,?_⟩
  intro α hα hSmall
  have hαReal : 0 < (α:ℝ) := by exact_mod_cast hα
  have hατ : (α:ℝ) < (τ:ℝ) := by exact_mod_cast hSmall
  rw [show (τ:ℝ) = (r:ℝ)*cWP/(Λ₀:ℝ) from Real.coe_toNNReal _ hPos.le] at hατ
  have hMul := (lt_div_iff₀ hΛReal).mp hατ
  have hTarget : (Λ₀:ℝ) ≤ (r:ℝ)/(α:ℝ)*cWP := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hαReal).mpr (by simpa only [mul_comm] using hMul.le)
  have hScale : 0 < (r:ℝ)/(α:ℝ)*cWP := mul_pos (div_pos hrReal hαReal) actual_cWP_pos
  let tangentScale := ((r:ℝ)/(α:ℝ)*cWP).toNNReal
  have hTangent : 0 < (tangentScale:ℝ) := Real.toNNReal_pos.mpr hScale
  have hTangentLarge : Λ₀ ≤ tangentScale := by
    have h : (Λ₀:ℝ) ≤ (tangentScale:ℝ) := by
      rw [show (tangentScale:ℝ) = (r:ℝ)/(α:ℝ)*cWP from Real.coe_toNNReal _ hScale.le]
      exact hTarget
    exact_mod_cast h
  exact hBig tangentScale hTangent hTangentLarge

end WP.V5.Brownian.BC.WPQStarClassCoupling
