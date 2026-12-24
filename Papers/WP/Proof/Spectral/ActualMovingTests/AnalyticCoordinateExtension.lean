import Papers.WP.Proof.Spectral.ActualMovingTests.SmoothCoordinate
import Papers.WP.Proof.Analysis.PositiveAnalyticEGF

/-! The actual even entire Fourier multiplier has an entire power series in
the squared imaginary coordinate. The extension is analytic at zero. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace WP.V5.Spectral.ActualMovingTests

open Set Filter MeasureTheory WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.MultiplierProperties WP.V5.Spectral.MultiplierExistence
open scoped ENNReal NNReal _root_.Topology

/-- The original Fourier coordinate has an analytic extension beyond its
closed source interval. It is the restriction of the even Taylor series
of the very same multiplier, with its powers halved. -/
theorem coordinate_analytic_extension (b : HuangMultiplier) :
    ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g univ ∧ ∀ t : ℝ, 0 ≤ t → g t = coordinate b t := by
  let F : ℂ → ℂ := fun z => b.f (Complex.I*z)
  have hEven : Function.Even F := by
    intro z
    let f : ℝ → ℂ := fun u => (b.h u:ℂ)*Complex.exp (-Complex.I*(Complex.I*z)*(u:ℂ))
    have hEq : (fun u : ℝ => (b.h u:ℂ)*Complex.exp (-Complex.I*(Complex.I*(-z))*(u:ℂ))) =
        fun u => f (-u) := by
      funext u
      simp only [f,multiplier_h_even b u, Complex.ofReal_neg]
      congr 2
      ring
    change (∫ u : ℝ, (b.h u:ℂ)*Complex.exp (-Complex.I*(Complex.I*(-z))*(u:ℂ))) =
      ∫ u : ℝ, f u
    rw [hEq]
    exact integral_neg_eq_self f volume
  have hEntire : Differentiable ℂ F :=
    (multiplier_f_differentiable b).comp (show Differentiable ℂ (fun z : ℂ => Complex.I*z) by fun_prop)
  let p := cauchyPowerSeries F 0 1
  have hp : HasFPowerSeriesOnBall F p 0 ⊤ := hEntire.hasFPowerSeriesOnBall 0 (R := 1) (by norm_num)
  have hpR : p.radius = ⊤ := top_unique hp.r_le
  have hOdd (n : ℕ) (hn : Odd n) : p.coeff n = 0 := by
    have hDeriv := iteratedDeriv_comp_neg n F (0:ℂ)
    rw [show (fun z => F (-z)) = F from funext hEven, neg_zero, hn.neg_one_pow] at hDeriv
    simp only [neg_one_smul] at hDeriv
    have hz : iteratedDeriv n F 0 = 0 := by linear_combination (1/2:ℂ)*hDeriv
    have h := hp.factorial_smul (1:ℂ) n
    rw [← iteratedDeriv_eq_iteratedFDeriv] at h
    change n.factorial • p.coeff n = iteratedDeriv n F 0 at h
    rw [hz,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)
  have hpEval (n : ℕ) (z : ℂ) : p n (fun _ => z) = z^n * p.coeff n := by
    change p n (fun _ => z) = z^n * p n (fun _ => 1)
    simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,Fintype.card_fin] using
      (p n).map_smul_univ (fun _ => z) (fun _ => (1:ℂ))
  let q := FormalMultilinearSeries.ofScalars ℂ (fun n => p.coeff (2*n))
  have hqR : q.radius = ⊤ := by
    apply q.radius_eq_top_of_summable_norm
    intro r
    let s : ℝ≥0 := ⟨Real.sqrt (r:ℝ), Real.sqrt_nonneg _⟩
    have hSq : (s:ℝ)^2 = r := Real.sq_sqrt r.property
    have hSumm := p.summable_norm_mul_pow (r := s) (hpR.symm ▸ ENNReal.coe_lt_top)
    have hEvenSumm := hSumm.comp_injective (i := fun n : ℕ => 2*n) (fun i j h => by
      change 2*i = 2*j at h
      omega)
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hEvenSumm
    intro n
    change ‖q n‖ * (r:ℝ)^n ≤ ‖p (2*n)‖ * (s:ℝ)^(2*n)
    rw [pow_mul,hSq,show q = FormalMultilinearSeries.ofScalars ℂ (fun n => p.coeff (2*n)) from rfl,
      FormalMultilinearSeries.ofScalars_norm]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg r.property _)
    change ‖p (2*n) (fun _ => 1)‖ ≤ ‖p (2*n)‖
    simpa only [norm_one, Finset.prod_const_one, mul_one] using
      ((p (2*n)).le_opNorm (fun _ => (1:ℂ)))
  have hq := q.hasFPowerSeriesOnBall (hqR.symm ▸ ENNReal.zero_lt_top)
  let Ev : Set ℕ := {n : ℕ | Even n}
  let e : ℕ ≃ Ev := Equiv.ofBijective (fun n => ⟨2*n,⟨n,by omega⟩⟩) ⟨
    fun i j h => by
      have h' := congrArg Subtype.val h
      change 2*i = 2*j at h'
      omega,
    fun n => by
      obtain ⟨k,hk⟩ := n.property
      exact ⟨k,Subtype.ext (by change 2*k = n.val; omega)⟩⟩
  have hSquare (z : ℂ) : q.sum (z^2) = F z := by
    let term (n : ℕ) : ℂ := p n (fun _ => z)
    have hT : z ∈ Metric.eball (0:ℂ) (⊤:ℝ≥0∞) := edist_lt_top _ _
    have hSum := (hp.hasSum hT).tsum_eq
    rw [zero_add] at hSum
    calc
      q.sum (z^2) = ∑' n : ℕ, p (2*n) (fun _ => z) := by
        apply tsum_congr
        intro n
        rw [hpEval]
        change FormalMultilinearSeries.ofScalars ℂ (fun n => p.coeff (2*n)) n
          (fun _ => z^2) = z^(2*n)*p.coeff (2*n)
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,pow_mul,mul_comm]
      _ = ∑' n : Ev, term n.val := e.tsum_eq (fun n : Ev => term n.val)
      _ = ∑' n : ℕ, Ev.indicator term n := tsum_subtype Ev term
      _ = ∑' n : ℕ, term n := by
        apply tsum_congr
        intro n
        by_cases hn : n ∈ Ev
        · exact Set.indicator_of_mem hn term
        · rw [Set.indicator_of_notMem hn]
          change 0 = p n (fun _ => z)
          rw [hpEval,hOdd n (Nat.not_even_iff_odd.mp hn),mul_zero]
      _ = F z := hSum
  refine ⟨fun t : ℝ => (q.sum (t:ℂ)).re, ?_,?_⟩
  · intro t _
    apply WP.Analysis.real_restriction_analyticAt
    apply hq.analyticAt_of_mem
    rw [hqR]
    exact edist_lt_top _ _
  · intro t ht
    have he : ((Real.sqrt t:ℝ):ℂ)^2 = (t:ℂ) := by exact_mod_cast Real.sq_sqrt ht
    change (q.sum (t:ℂ)).re = _
    rw [←he,hSquare]
    change (b.f (Complex.I * ((Real.sqrt t:ℝ):ℂ))).re = _
    rw [imaginary_axis]
    rfl

end WP.V5.Spectral.ActualMovingTests
