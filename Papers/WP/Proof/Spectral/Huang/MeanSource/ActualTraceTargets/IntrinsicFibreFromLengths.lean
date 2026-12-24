import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.CarrierTarget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Quantitative control of the actual normalized intrinsic orbital fibre. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.ActualTraceReview
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFullFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Finset MeasureTheory Set Real
open scoped Classical

private theorem abs_filling_repetition_le (f : ℝ → ℝ) (B₀ L : ℝ)
    (hf : ∀ s, |f s| ≤ B₀) (hL : 0 < L) (j : ℕ) (hj : 1 ≤ j) :
    |L * f ((j : ℝ) * L) / sinh ((j : ℝ) * L / 2)| ≤ 2 * B₀ := by
  have hB₀ : 0 ≤ B₀ := (abs_nonneg (f 0)).trans (hf 0)
  have hj₁ : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have harg : L / 2 ≤ (j : ℝ) * L / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hj₁) hL.le]
  have hden := harg.trans (self_le_sinh_iff.mpr (by positivity))
  have hden_pos : 0 < sinh ((j : ℝ) * L / 2) := (half_pos hL).trans_le hden
  rw [abs_div, abs_mul, abs_of_nonneg hL.le, abs_of_pos hden_pos]
  apply (div_le_iff₀ hden_pos).mpr
  calc
    L * |f ((j : ℝ) * L)| ≤ L * B₀ := mul_le_mul_of_nonneg_left (hf _) hL.le
    _ = (2 * B₀) * (L / 2) := by ring
    _ ≤ (2 * B₀) * sinh ((j : ℝ) * L / 2) :=
      mul_le_mul_of_nonneg_left hden (by positivity)

private theorem abs_filling_repeat_sum_le (f : ℝ → ℝ) (T B₀ L : ℝ)
    (hT : 0 ≤ T) (hf : ∀ s, |f s| ≤ B₀) (hL : 1 ≤ L) :
    |∑ j ∈ Finset.Icc 1 ⌊T / L⌋₊, L * f ((j : ℝ) * L) / sinh ((j : ℝ) * L / 2)| ≤
      (1 + T) * (2 * B₀) := by
  have hB₀ : 0 ≤ B₀ := (abs_nonneg (f 0)).trans (hf 0)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN : ((Finset.Icc 1 ⌊T / L⌋₊).card : ℝ) ≤ 1 + T := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.floor_le (div_nonneg hT hL₀.le)).trans
      ((div_le_self hT hL).trans (by linarith))
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 ⌊T / L⌋₊, |L * f ((j : ℝ) * L) / sinh ((j : ℝ) * L / 2)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 ⌊T / L⌋₊, (2 * B₀) :=
      Finset.sum_le_sum (fun j hj => abs_filling_repetition_le f B₀ L hf hL₀ j
        (Finset.mem_Icc.mp hj).1)
    _ ≤ (1 + T) * (2 * B₀) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hN (by positivity)

/-- The true repetitions in Huang's intrinsic orbital sum contribute at
most its short catalogue cardinality times `2 (1+T) B₀`. -/
theorem abs_huangFillingOrbital_le_short {h a k : ℕ} {x : Fin k → ℝ}
    (S : HuangBorderedSurface.{u, w} h a k x) (f : ℝ → ℝ) (T B₀ : ℝ)
    (hTest : HuangTest f T B₀)
    (hlen : ∀ γ : S.model.curves.Primitive, FullFilling S.model S.boundary γ →
      1 ≤ S.model.curves.length γ) :
    |huangFillingOrbital S f T| ≤ ((S.model.curves.short T).card : ℝ) * ((1 + T) * (2 * B₀)) := by
  unfold huangFillingOrbital
  let short := (S.model.curves.short T).filter (FullFilling S.model S.boundary)
  calc
    _ ≤ ∑ γ ∈ short, |∑ ν ∈ Finset.Icc 1 ⌊T / S.model.curves.length γ⌋₊,
      S.model.curves.length γ * f ((ν : ℝ) * S.model.curves.length γ) /
        sinh ((ν : ℝ) * S.model.curves.length γ / 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _γ ∈ short, (1 + T) * (2 * B₀) := by
      exact Finset.sum_le_sum (fun γ hγ => abs_filling_repeat_sum_le f T B₀ _
        hTest.1 hTest.2.2.2.2.1 (hlen γ (Finset.mem_filter.mp hγ).2))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (short.card : ℝ) ≤ ((S.model.curves.short T).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le (s := S.model.curves.short T)
          (p := FullFilling S.model S.boundary)
      exact mul_le_mul_of_nonneg_right hc
        (by have := hTest.1; have := hTest.2.1; positivity)

/-- Pointwise and normalized bounds from the actual primitive count and
two full-filling length inequalities on the same bordered family. -/
theorem intrinsicFibreBounds_of_pointwise {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (M : HuangBorderedModuliFamily.{u, v, w} G)
    (C : ℝ) (_hC : 0 ≤ C)
    (hCount : ∀ (h a k : ℕ) (hs : Stable h (a + k)), 1 ≤ k →
      ∀ (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (X : G.Moduli h (a + k) (carrierBoundaryLengths a x))
        (T : ℝ), 0 ≤ T →
        (((M.realize h a k hs x hx X).model.curves.short T).card : ℝ) ≤
          C * (carrierComplexity h a k : ℝ) * exp T)
    (hLengths : ∀ (h a k : ℕ) (hs : Stable h (a + k)), 1 ≤ k →
      ∀ (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (X : G.Moduli h (a + k) (carrierBoundaryLengths a x)),
        let S := M.realize h a k hs x hx X
        ∀ γ : S.model.curves.Primitive, FullFilling S.model S.boundary γ →
          (∑ i, x i) ≤ 2 * S.model.curves.length γ ∧
          (carrierComplexity h a k : ℝ) ≤ 2 * S.model.curves.length γ / π) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : Stable h (a + k)), 1 ≤ k →
      ∀ (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (f : ℝ → ℝ) (T B₀ : ℝ), HuangTest f T B₀ →
        (∀ X, |huangFillingOrbital (M.realize h a k hs x hx X) f T| ≤
          K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B₀) ∧
        |huangCarrierFibre G M h a k hs x f T| ≤
          K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B₀ ∧
        (2 * T < ∑ i, x i → huangCarrierFibre G M h a k hs x f T = 0) ∧
        (2 * T / π < (carrierComplexity h a k : ℝ) → huangCarrierFibre G M h a k hs x f T = 0) := by
  refine ⟨max 1 (2 * C), le_max_left _ _, ?_⟩
  intro h a k hs hk x hx f T B₀ hf
  let m := carrierComplexity h a k
  let L := carrierBoundaryLengths a x
  let S := M.realize h a k hs x hx
  let vol := wpVolume G h (a + k) L
  let bound := max 1 (2 * C) * (m : ℝ) * (1 + T) * exp T * B₀
  have hm : (1 : ℝ) ≤ (m : ℝ) := by
    have hs₁ := hs
    unfold Stable at hs₁
    have hpos : 1 ≤ m := by dsimp [m, carrierComplexity]; omega
    exact_mod_cast hpos
  have hT := hf.1
  have hB₀ := hf.2.1
  have hBound : 0 ≤ bound := by
    have hmC : (0 : ℝ) ≤ max 1 (2 * C) := zero_le_one.trans (le_max_left _ _)
    dsimp [bound]
    positivity
  have hPoint (X) : |huangFillingOrbital (S X) f T| ≤ bound := by
    have hshort := hCount h a k hs hk x hx X T hT
    apply (abs_huangFillingOrbital_le_short (S X) f T B₀ hf ?_).trans
    · calc
        _ ≤ (C * (m : ℝ) * exp T) * ((1 + T) * (2 * B₀)) :=
          mul_le_mul_of_nonneg_right hshort (by positivity)
        _ = (2 * C) * (m : ℝ) * (1 + T) * exp T * B₀ := by ring
        _ ≤ bound := by
          dsimp only [bound]
          gcongr
          exact le_max_right _ _
    · intro γ hγ
      have hlen := (hLengths h a k hs hk x hx X γ hγ).2
      have hπ : π ≤ 2 * (S X).model.curves.length γ := by
        simpa only [one_mul] using (le_div_iff₀ Real.pi_pos).mp (hm.trans hlen)
      linarith [Real.pi_gt_three]
  have hfibre : huangCarrierFibre G M h a k hs x f T =
      (∫ X, huangFillingOrbital (S X) f T ∂G.wpMeasure h (a + k) L) / vol := by
    simp only [huangCarrierFibre, dite_eq_left hx, L, S, vol]
  have hzero (hBad : (2*T < ∑ i, x i) ∨ (2*T / π < (m : ℝ))) :
      huangCarrierFibre G M h a k hs x f T = 0 := by
    have hEach (X) : huangFillingOrbital (S X) f T = 0 := by
      unfold huangFillingOrbital
      apply Finset.sum_eq_zero
      intro γ hγ
      have hγT : (S X).model.curves.length γ ≤ T :=
        ((S X).model.curves.mem_short T γ).mp (Finset.mem_filter.mp hγ).1
      have hlen := hLengths h a k hs hk x hx X γ (Finset.mem_filter.mp hγ).2
      rcases hBad with hbad | hbad
      · exact (not_lt_of_ge (hlen.1.trans (by linarith)) hbad).elim
      · have hcmp : (m : ℝ) ≤ 2 * T / π :=
          hlen.2.trans (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le)
        exact (not_lt_of_ge hcmp hbad).elim
    simp only [hfibre, hEach, integral_zero, zero_div]
  refine ⟨hPoint, ?_, fun hBad => hzero (.inl hBad), fun hBad => hzero (.inr hBad)⟩
  rw [hfibre]
  have hvol : 0 ≤ vol := ENNReal.toReal_nonneg
  rcases hvol.eq_or_lt with hv | hv
  · simpa only [← hv, div_zero, abs_zero] using hBound
  · have : IsFiniteMeasure (G.wpMeasure h (a + k) L) :=
      ⟨lt_top_iff_ne_top.mpr (G.finite_volume h (a + k) L hs
        (carrier_lengths_nonnegative a x hx))⟩
    rw [abs_div, abs_of_pos hv]
    apply (div_le_iff₀ hv).mpr
    simpa only [Real.norm_eq_abs, vol, wpVolume, measureReal_def] using
      (norm_integral_le_of_norm_le_const
        (μ := G.wpMeasure h (a + k) L) (C := bound)
        (f := fun X => huangFillingOrbital (S X) f T) (Filter.Eventually.of_forall
          (fun X => by simpa only [Real.norm_eq_abs] using hPoint X)))

/-- Passage from the original pointwise filling geometry and short catalogue
to the exact normalized original WP fibre. -/
theorem actualIntrinsicFibreTarget_of_pointwise {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (C : ℝ) (_hC : 0 ≤ C)
    (hCount : ∀ (h a k : ℕ) (hs : Stable h (a + k)), 1 ≤ k →
      ∀ (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (X : G.Moduli h (a + k) (carrierBoundaryLengths a x))
        (T : ℝ), 0 ≤ T →
        (((A.bordered.realize h a k hs x hx X).model.curves.short T).card : ℝ) ≤
          C * (carrierComplexity h a k : ℝ) * exp T)
    (hLengths : ∀ (h a k : ℕ) (hs : Stable h (a + k)), 1 ≤ k →
      ∀ (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (X : G.Moduli h (a + k) (carrierBoundaryLengths a x)),
        let S := A.bordered.realize h a k hs x hx X
        ∀ γ : S.model.curves.Primitive, FullFilling S.model S.boundary γ →
          (∑ i, x i) ≤ 2 * S.model.curves.length γ ∧
          (carrierComplexity h a k : ℝ) ≤ 2 * S.model.curves.length γ / π) :
    actualIntrinsicFibreTarget G H A B W D := by
  obtain ⟨K, hK, hBound⟩ := intrinsicFibreBounds_of_pointwise G A.bordered C _hC hCount hLengths
  exact ⟨K, hK, fun h a k hs hk x hx f T B₀ hf => (hBound h a k hs hk x hx f T B₀ hf).2⟩

end WP.V5.Spectral.ActualTraceReview
