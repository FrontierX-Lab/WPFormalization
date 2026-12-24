import Papers.WP.Proof.Spectral.Huang.Bump.MovingMultiplier
import Papers.WP.Proof.Spectral.ActualMovingTests.Complete
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalSpectralObjects
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The literal moving tests, Chebyshev truncation and endpoint from
(K.1)–(K.2) on the same multiplier used by the actual Huang trace. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.ActualMeanCorrection

open CriticalCountProof CriticalMeanProof ActualMovingTests Polynomial Set Filter
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

theorem trace_moving_multiplier_coordinate (b : HuangBump) (ell : ℝ) :
    coordinate (traceMovingMultiplier b) (1/4-ell) = exceptionalMultiplier b ell := rfl

/-- The compact smooth extension agrees with the actual original test on
a neighborhood of the full closed multiplier interval, including `a₀`. -/
def actualMovingTraceXi (b : HuangBump) (φ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  (1-Real.smoothTransition (x-(huangMultiplierA b+1)))*lawfulXi (traceMovingMultiplier b) φ c x

private theorem moving_trace_xi_eq_lawful (b : HuangBump) (φ : ℝ → ℝ) (c : ℝ)
    {x : ℝ} (hx : x ≤ huangMultiplierA b+1) :
    actualMovingTraceXi b φ c x = lawfulXi (traceMovingMultiplier b) φ c x := by
  rw [actualMovingTraceXi, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx),sub_zero,one_mul]

private theorem moving_trace_xi_lawful_eventuallyEq (b : HuangBump) (φ : ℝ → ℝ) (c : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 (huangMultiplierA b)) :
    actualMovingTraceXi b φ c =ᶠ[𝓝 x] lawfulXi (traceMovingMultiplier b) φ c := by
  filter_upwards [Iio_mem_nhds (hx.2.trans_lt (lt_add_one _))] with y hy
  exact moving_trace_xi_eq_lawful b φ c hy.le

/-- Both printed test alternatives give the same actual exceptional test,
with zero support near `[0,1]` and no extra endpoint condition. -/
theorem actual_moving_trace_xi_exceptional (b : HuangBump) (φ : ℝ → ℝ) (a c : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (hGap : ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0) :
    ExceptionalTest (actualMovingTraceXi b φ c) := by
  let m := traceMovingMultiplier b
  let A := huangMultiplierA b
  let u := coordinate m (a*c^2)
  have hu : 1 < u := coordinate_gt_one m (mul_pos ha (sq_pos_of_pos hc))
  have hd : ContDiff ℝ (⊤:ℕ∞) (fun x : ℝ => 1-Real.smoothTransition (x-(A+1))) := by
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hS : tsupport (actualMovingTraceXi b φ c) ⊆ Icc u (A+2) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change actualMovingTraceXi b φ c x ≠ 0 at hx
    refine ⟨le_of_not_gt ?_,le_of_not_gt ?_⟩
    · intro h
      have hz := lawfulPsi_zero_below_coordinate m φ a c ha hc hGap h
      apply hx
      simp only [actualMovingTraceXi,lawfulXi,hz,zero_div,mul_zero,m]
    · intro h
      have h' : 1 ≤ x-(A+1) := by linarith
      apply hx
      rw [actualMovingTraceXi,Real.smoothTransition.one_of_one_le h',sub_self,zero_mul]
  exact ⟨hd.mul (lawfulXi_contDiff m φ a c ha hc hGap hφ),
    isCompact_Icc.of_isClosed_subset isClosed_closure hS,fun _ hx => hu.trans_le (hS hx).1⟩

/-- The positive-exceptional spectral term uses the original deficit input,
with the exact multiplier endpoint from the same source bump. -/
theorem actual_moving_trace_test_eval (b : HuangBump) (φ : ℝ → ℝ) (c ell : ℝ)
    (hφ₀ : φ 0 = 0) (hpos : 0 < ell) (hquarter : ell < 1/4) :
    let x := exceptionalMultiplier b ell
    x*actualMovingTraceXi b φ c x = φ ((1/4-ell)/c^2) := by
  dsimp only
  let m := traceMovingMultiplier b
  let x := coordinate m (1/4-ell)
  have hδ : 0 ≤ 1/4-ell := sub_nonneg.mpr hquarter.le
  have hx : x ∈ Icc 1 m.endpoint := coordinate_mapsTo m ⟨hδ,by linarith⟩
  change x*actualMovingTraceXi b φ c x = _
  have hCap : x ≤ huangMultiplierA b+1 := by
    have h := hx.2.trans_lt (lt_add_one (m.endpoint))
    rw [show m.endpoint = huangMultiplierA b from trace_moving_multiplier_endpoint b] at h
    exact h.le
  rw [moving_trace_xi_eq_lawful b φ c hCap,lawfulXi]
  have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx.1).ne'
  rw [mul_div_cancel₀ _ hx0]
  exact lawfulPsi_coordinate m φ hφ₀ c hδ

private theorem moving_trace_iteratedDeriv_congr {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) (j : ℕ) : iteratedDeriv j f x = iteratedDeriv j g x := by
  have h' : f =ᶠ[𝓝[(Set.univ : Set ℝ)] x] g := by simpa only [nhdsWithin_univ] using h
  simpa only [iteratedDerivWithin_univ] using h'.iteratedDerivWithin_eq (n:=j) h.eq_of_nhds

private theorem jetBound_of_compactDerivativeNorm_le {f : ℝ → ℝ} {A C : ℝ} {m : ℕ}
    (hf : ContDiff ℝ (⊤:ℕ∞) f) (hC : 0 ≤ C) (hNorm : compactDerivativeNorm A m f ≤ C) :
    JetBound m A f C := by
  have hCont : ∀ j : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ x ∈ Icc 0 A, |iteratedDeriv j f x| ≤ D := by
    intro j
    have hc := (hf.continuous_iteratedDeriv j (by simp)).abs
    obtain ⟨D,hD⟩ := (isCompact_Icc.image hc).bddAbove
    refine ⟨max D 0+1,by positivity,?_⟩
    intro x hx
    exact (hD (mem_image_of_mem _ hx)).trans (by linarith [le_max_left D 0])
  obtain ⟨D,_,hD⟩ := ScaledComposition.finite_uniform_bound
    (fun j x => |iteratedDeriv j f x|) (Icc 0 A) hCont m
  have hB : BddAbove {v : ℝ | ∃ j : ℕ, j ≤ m ∧ ∃ x ∈ Icc 0 A, v = |iteratedDeriv j f x|} := by
    refine ⟨D,?_⟩
    rintro _ ⟨j,hj,x,hx,rfl⟩
    exact hD j hj x hx
  refine ⟨hC,?_⟩
  intro j hj x hx
  exact (le_csSup hB ⟨j,hj,x,hx,rfl⟩).trans hNorm

/-- (K.1) and (K.2) for the actual compact test in the trace calculation.
The finite correction jet estimate is on the same closed endpoint interval. -/
theorem actual_moving_trace_chebyshev_budget (b : HuangBump) (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (hgap : ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0)
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T ≤ t → φ t = V) (K m : ℕ) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ c ∈ Ioc (0:ℝ) 1,
      let ξ := actualMovingTraceXi b φ c
      let A := huangMultiplierA b
      ExceptionalTest ξ ∧ JetBound m A ξ (M/c^(2*m)) ∧
      ∀ Q : ℕ, 1 ≤ Q →
        let p := actualChebyshevR (traceMovingMultiplier b) φ c Q
        (Polynomial.X*p).natDegree ≤ Q ∧ JetBound m A (fun x => p.eval x-ξ x)
          (C*(Q:ℝ)^(-(K:ℤ))*c^(-(2*(K+2*m+2):ℕ):ℤ)) := by
  let f := traceMovingMultiplier b
  obtain ⟨a,ha,hGap⟩ := hgap
  obtain ⟨M,hM,hMbound⟩ := lawfulXi_uniform_compactDerivativeNorm f φ hφ ⟨a,ha,hGap⟩ htail m
  obtain ⟨C,hC,hCbound⟩ := actual_chebyshev_bound f φ hφ ⟨a,ha,hGap⟩ htail K m
  refine ⟨M,C,hM,hC,?_⟩
  intro c hc
  dsimp only
  have hξ : ExceptionalTest (actualMovingTraceXi b φ c) :=
    actual_moving_trace_xi_exceptional b φ a c ha hc.1 hφ hGap
  have hLaw := lawfulXi_contDiff f φ a c ha hc.1 hGap hφ
  have hA : f.endpoint = huangMultiplierA b := trace_moving_multiplier_endpoint b
  have hMnorm := jetBound_of_compactDerivativeNorm_le hLaw (div_nonneg hM.le (pow_nonneg hc.1.le _)) (hMbound c hc)
  refine ⟨hξ,⟨hMnorm.1,?_⟩,?_⟩
  · intro j hj x hx
    have hJet := moving_trace_iteratedDeriv_congr (moving_trace_xi_lawful_eventuallyEq b φ c hx) j
    rw [hJet]
    exact hMnorm.2 j hj x (hA.symm ▸ hx)
  · intro Q hQ
    let p := actualChebyshevR f φ c Q
    have hSmooth : ContDiff ℝ (⊤:ℕ∞) (fun x => p.eval x-lawfulXi f φ c x) :=
      (by simpa using p.contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞) : ContDiff ℝ (⊤:ℕ∞) fun x => p.eval x).sub hLaw
    have hD := hCbound c hc Q hQ
    have hE : 0 ≤ C*(Q:ℝ)^(-(K:ℤ))*c^(-(2*(K+2*m+2):ℕ):ℤ) :=
      mul_nonneg (mul_nonneg hC.le (zpow_nonneg (Nat.cast_nonneg _) _)) (zpow_nonneg hc.1.le _)
    have hJet := jetBound_of_compactDerivativeNorm_le hSmooth hE hD
    refine ⟨actualChebyshevV_natDegree f φ c hQ,⟨hJet.1,?_⟩⟩
    intro j hj x hx
    have hEq : (fun y => p.eval y-actualMovingTraceXi b φ c y) =ᶠ[𝓝 x]
        (fun y => p.eval y-lawfulXi f φ c y) := by
      filter_upwards [moving_trace_xi_lawful_eventuallyEq b φ c hx] with y hy
      rw [hy]
    rw [moving_trace_iteratedDeriv_congr hEq j]
    exact hJet.2 j hj x (hA.symm ▸ hx)

end WP.V5.Spectral.ActualMeanCorrection
