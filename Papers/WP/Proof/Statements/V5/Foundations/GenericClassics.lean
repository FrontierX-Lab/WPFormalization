import Papers.WP.Proof.Volumes.FixedCuspGevrey
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.WP.Proof.Analysis.V5Foundations.EntireOrder.ActualKernelEntireOrder
import Papers.WP.Proof.Analysis.V5Foundations.EntireOrder.HadamardOrderHalf
import Papers.WP.Proof.Analysis.V5Foundations.ActualAZeroProduct
import Papers.WP.Proof.Analysis.KernelGrowth
import Papers.WP.Proof.Statements.Kernels
import Papers.WP.Proof.Analysis.V5Foundations.OrdinaryReuse.Basic
import Papers.WP.Proof.Statements.Volumes
import Papers.WP.Proof.Analysis.V5Foundations.OrdinaryReuse.Implicit
import Papers.WP.Proof.Analysis.V5Foundations.OrdinaryReuse.Gamma
import Papers.WP.Proof.Analysis.RoucheFiniteZeros
import Math.Analysis.PringsheimShift

/-! Classical results on analytic functions, probability mass functions and
the full fixed-cusp asymptotic expansion of the numerical volume model. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Set Filter MeasureTheory
open scoped Topology BigOperators

/-- Blueprint v5:ext:hadamard-order-half. Multiplicities are specified by the
actual analytic zero order; each fibre of the zero list is finite. Local
uniform convergence is part of this statement, and repeated zeros are allowed. -/
theorem hadamard_order_half (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h0 : f 0 ≠ 0) (horder : entireOrder f = 1 / 2) (roots : ℕ → ℂ)
    (hroots : ∀ z : ℂ, {j | roots j = z}.Finite ∧
      {j | roots j = z}.ncard = analyticOrderNatAt f z) :
    (∀ z : ℂ, HasProd (fun j => 1-z/roots j) (f z/f 0)) ∧
    (∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn
      (fun n : ℕ => fun z : ℂ => f 0 * ∏ j ∈ Finset.range n, (1-z/roots j))
      f atTop (Metric.closedBall 0 R)) := by
  exact hadamard_order_half_proved f hf h0 horder roots hroots

open scoped NNReal ENNReal in
/-- Blueprint v5:ext:pringsheim. No analytic continuation across the positive
point of a finite positive convergence circle is possible. -/
theorem pringsheim_nonnegative (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (R : ℝ) (hR : 0 < R)
    (hrad : (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))).radius = ENNReal.ofReal R) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Metric.ball 0 R ∪ Metric.ball (R:ℂ) ε) ∧
      ∀ z : ℂ, ‖z‖ < R → F z = ∑' n : ℕ, (a n:ℂ)*z^n := by
  intro ε hε h
  obtain ⟨F, hDiff, hEq⟩ := h
  let ρ : ℝ≥0 := Real.toNNReal R
  have hρ : 0 < ρ := Real.toNNReal_pos.mpr hR
  have hρR : (ρ : ℝ) = R := Real.coe_toNNReal _ hR.le
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hp : p.radius = (ρ : ℝ≥0∞) := hrad
  have hSeries : HasFPowerSeriesOnBall F p 0 ρ := by
    refine ⟨hp.ge, ENNReal.coe_pos.mpr hρ, ?_⟩
    intro z hz
    have hzR : ‖z‖ < R := by
      simpa only [Metric.eball_coe, hρR, mem_ball_zero_iff] using hz
    have hzSeries : z ∈ Metric.eball (0 : ℂ) p.radius := hp ▸ hz
    have ht := p.hasSum hzSeries
    have hTerms (n : ℕ) : p n (fun _ => z) = (a n : ℂ) * z ^ n := by
      simpa only [p, smul_eq_mul] using
        (FormalMultilinearSeries.ofScalars_apply_eq (c := fun n => (a n : ℂ)) z n)
    simp only [hTerms] at ht
    rw [zero_add, hEq z hzR, ht.tsum_eq]
    simpa only [hTerms] using ht
  have hAnalytic : AnalyticAt ℂ F (ρ : ℂ) := by
    have heq : (ρ : ℂ) = (R : ℂ) := by exact_mod_cast hρR
    rw [heq]
    exact hDiff.analyticOnNhd (Metric.isOpen_ball.union Metric.isOpen_ball) _
      (mem_union_right _ (Metric.mem_ball_self hε))
  exact WP.Analysis.nonnegative_series_not_analytic_at_radius a ha ρ hρ hp F hSeries hAnalytic

/-- Multiplicity count in an open disk, using the actual analytic order. -/
def diskZeroCount (f : ℂ → ℂ) (R : ℝ) : ℕ :=
  ∑ᶠ z : {z : ℂ // z ∈ Metric.ball 0 R ∧ f z = 0}, analyticOrderNatAt f z.val

private theorem diskZeroCount_eq_divisor_sum (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, f z ≠ 0) :
    (diskZeroCount f R : ℤ) = ∑ᶠ z, MeromorphicOn.divisor f (Metric.closedBall 0 R) z := by
  classical
  let Z := {z : ℂ | z ∈ Metric.ball 0 R ∧ f z = 0}
  let U := Metric.closedBall (0 : ℂ) R
  let d := MeromorphicOn.divisor f U
  have hRs : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
    simp [Complex.norm_real, abs_of_pos hR]
  have hRc : (R : ℂ) ∈ U := Metric.sphere_subset_closedBall hRs
  have horderR : meromorphicOrderAt f (R : ℂ) = 0 :=
    (hf _ hRc).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hb _ hRs)
  have hfinite : ∀ z ∈ U, meromorphicOrderAt f z ≠ ⊤ := by
    intro z hz
    exact hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (0 : ℂ) R).isPreconnected hRc hz (by rw [horderR]; simp)
  have hs : ∀ z, z ∈ d.support ↔ z ∈ Z := by
    intro z
    rw [WP.Analysis.mem_divisor_support_iff hf hfinite]
    constructor
    · rintro ⟨hz, hzero⟩
      have hle := Metric.mem_closedBall.mp hz
      have hne : dist z 0 ≠ R := fun heq => hb z (Metric.mem_sphere.mpr heq) hzero
      exact ⟨Metric.mem_ball.mpr (lt_of_le_of_ne hle hne), hzero⟩
    · rintro ⟨hz, hzero⟩
      exact ⟨Metric.ball_subset_closedBall hz, hzero⟩
  have hZ : Z.Finite := (d.finiteSupport (isCompact_closedBall 0 R)).subset
    (fun z hz => (hs z).mpr hz)
  let : Finite Z := hZ.to_subtype
  change ((∑ᶠ (z : Z), analyticOrderNatAt f z.val : ℕ) : ℤ) = ∑ᶠ z, d z
  rw [Nat.cast_finsum,
    finsum_subtype_eq_finsum_cond (f := fun z : ℂ => (analyticOrderNatAt f z : ℤ))
      (fun z => z ∈ Z)]
  apply finsum_congr
  intro z
  by_cases hz : z ∈ Z
  · have huz : z ∈ U := Metric.ball_subset_closedBall hz.1
    have hd : d z = (analyticOrderNatAt f z : ℤ) := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf huz]
      unfold analyticOrderNatAt
      by_cases htop : analyticOrderAt f z = ⊤
      · simp [htop]
      · lift analyticOrderAt f z to ℕ using htop with n
        simp
    simp [hz, hd]
  · have hdz : d z = 0 := by
      by_contra hdz
      exact hz ((hs z).mp hdz)
    simp [hz, hdz]

/-- Blueprint v5:ext:rouche. The functions are analytic on a neighborhood of
the closed disk and the boundary inequality is strict. -/
theorem rouche_disk (f g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 R))
    (hboundary : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z - f z‖ < ‖f z‖) :
    diskZeroCount f R = diskZeroCount g R := by
  have hfn : ∀ z ∈ Metric.sphere (0 : ℂ) R, f z ≠ 0 := by
    intro z hz hzero
    have hh := hboundary z hz
    simp only [hzero, sub_zero, norm_zero] at hh
    exact (not_lt_of_ge (norm_nonneg (g z))) hh
  have hgn : ∀ z ∈ Metric.sphere (0 : ℂ) R, g z ≠ 0 := by
    intro z hz hzero
    have hh := hboundary z hz
    simp [hzero] at hh
  have heq := WP.Analysis.rouche_divisor_sum_eq_on g f R hR hg hf
    (fun z hz => by simpa only [norm_sub_rev] using hboundary z hz)
  rw [← diskZeroCount_eq_divisor_sum f R hR hf hfn,
    ← diskZeroCount_eq_divisor_sum g R hR hg hgn] at heq
  exact_mod_cast heq.symm

/-- Blueprint v5:ext:cauchy-coefficient. The Taylor coefficient is the actual
iterated derivative divided by n factorial. -/
theorem cauchy_coefficient (f : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖WP.coeff f n‖ ≤ M/R^n := by
  exact WP.V5.FoundationsOrdinaryReuse.cauchy_coefficient_proved f R M hR hf hM n

/-- Blueprint v5:ext:beta-integral, with positive real parameters. -/
theorem beta_integral_real (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (∫ t : ℝ in (0)..1, Real.rpow t (α-1)*Real.rpow (1-t) (β-1)) =
      Real.Gamma α*Real.Gamma β/Real.Gamma (α+β) := by
  exact WP.V5.FoundationsOrdinaryReuse.beta_integral_real_proved α β hα hβ

/-- Blueprint v5:ext:stirling. A uniform first relative remainder at positive
integer arguments; this supplies no growing-order Stirling expansion. -/
theorem stirling_first_relative_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |(n.factorial:ℝ)/(Real.sqrt (2*Real.pi*n)*((n:ℝ)/Real.exp 1)^n)-1| ≤ C/(n:ℝ) := by
  exact WP.V5.FoundationsOrdinaryReuse.stirling_first_relative_remainder_proved

/-- Characteristic function of an actual discrete probability law. -/
def integerCharacteristic (p : PMF ℤ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, ((p k).toReal:ℂ)*Complex.exp (Complex.I*(k:ℂ)*(t:ℂ))

private theorem integerMass_summable (p : PMF ℤ) : Summable (fun k => (p k).toReal) := by
  apply NNReal.summable_coe.mpr
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  simpa only [ENNReal.coe_toNNReal (p.apply_ne_top _)] using p.tsum_coe_ne_top

private theorem norm_integerMode (k : ℤ) (t : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  have h : Complex.I * (k : ℂ) * (t : ℂ) = Complex.I * (((k : ℝ) * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

private theorem integral_integerMode (k : ℤ) :
    (∫ t : ℝ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [intervalIntegral.integral_const]
    ring
  · have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
    simp only [hk, ite_false]
    rw [integral_exp_mul_complex hc]
    have h : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      calc
        _ = Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by congr 1; push_cast; ring
        _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h, sub_self, zero_div]

/-- Blueprint v5:ext:fourier, integer-lattice inversion for the actual PMF. -/
theorem integer_fourier_inversion (p : PMF ℤ) (m : ℤ) :
    ((p m).toReal:ℂ) = (1/(2*(Real.pi:ℂ))) *
      ∫ t : ℝ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I*(m:ℂ)*(t:ℂ))*integerCharacteristic p t := by
  let F (k : ℤ) (t : ℝ) := ((p k).toReal : ℂ) * Complex.exp (Complex.I * (k - m : ℤ) * (t : ℂ))
  have hNorm (k : ℤ) (t : ℝ) : ‖F k t‖ = (p k).toReal := by
    dsimp only [F]
    rw [norm_mul, norm_integerMode, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
  let ν := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hFI (k : ℤ) : Integrable (F k) ν := by
    have hCont : Continuous (F k) := by unfold F; fun_prop
    exact (hCont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi).1
  have hSum : Summable (fun k : ℤ => ∫ t, ‖F k t‖ ∂ν) := by
    simp_rw [hNorm, integral_const, smul_eq_mul]
    exact (integerMass_summable p).mul_left _
  have hTerm (t : ℝ) :
      Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) * integerCharacteristic p t = ∑' k, F k t := by
    unfold integerCharacteristic
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have hE : Complex.I * ((k - m : ℤ) : ℂ) * (t : ℂ) =
        -Complex.I * (m : ℂ) * (t : ℂ) + Complex.I * (k : ℂ) * (t : ℂ) := by push_cast; ring
    simp only [F, hE, Complex.exp_add]
    ring
  have hInt : (∫ t : ℝ in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) * integerCharacteristic p t) =
      ∑' k, ∫ t : ℝ in (-Real.pi)..Real.pi, F k t := by
    simp_rw [hTerm, intervalIntegral.integral_of_le hπ]
    exact (integral_tsum_of_summable_integral_norm hFI hSum).symm
  have hOne (k : ℤ) : (∫ t : ℝ in (-Real.pi)..Real.pi, F k t) =
      if k = m then ((p m).toReal : ℂ) * (2 * (Real.pi : ℂ)) else 0 := by
    unfold F
    rw [intervalIntegral.integral_const_mul, integral_integerMode]
    by_cases h : k = m
    · simp [h]
    · simp [h, sub_ne_zero.mpr h]
  rw [hInt]
  simp_rw [hOne]
  rw [tsum_eq_single m]
  · simp
    field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  · intro k hk
    simp [hk]

private theorem integer_sum_pmf_measure (p q : PMF ℤ) :
    (p.bind (fun i => q.map (fun j => i+j))).toMeasure =
      (p.toMeasure.prod q.toMeasure).map (fun z : ℤ × ℤ => z.1 + z.2) := by
  ext s hs : 1
  have hAdd : Measurable (fun z : ℤ × ℤ => z.1 + z.2) := measurable_of_countable _
  have hBind := PMF.toMeasure_bind_apply p (fun i : ℤ => q.map (fun j => i+j)) s hs
  rw [hBind, Measure.map_apply hAdd hs,
    Measure.prod_apply (hAdd hs), lintegral_countable']
  apply tsum_congr
  intro i
  rw [PMF.toMeasure_apply_singleton p i (MeasurableSet.singleton i),
    PMF.toMeasure_map_apply (fun j => i+j) q s (measurable_of_countable _) hs, mul_comm]
  rfl

private theorem integerCharacteristic_eq_charFun (p : PMF ℤ) (t : ℝ) :
    integerCharacteristic p t =
      MeasureTheory.charFun (p.toMeasure.map (fun k : ℤ => (k : ℝ))) t := by
  have hCast : Measurable (fun k : ℤ => (k : ℝ)) := measurable_of_countable _
  have hCont : Continuous (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) := by fun_prop
  let L (k : ℤ) := Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I)
  have hNorm (k : ℤ) : ‖L k‖ = 1 := by
    have hEq : L k = Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by unfold L; push_cast; ring_nf
    rw [hEq, norm_integerMode]
  have hI : Integrable L p.toMeasure := Integrable.mono' (integrable_const (1 : ℝ))
    ((measurable_of_countable L).aestronglyMeasurable)
    (Eventually.of_forall fun k => by simp [hNorm])
  rw [MeasureTheory.charFun_apply_real, integral_map hCast.aemeasurable hCont.aestronglyMeasurable,
    PMF.integral_eq_tsum p L hI, integerCharacteristic]
  apply tsum_congr
  intro k
  simp only [L, Complex.real_smul, Complex.ofReal_intCast]
  ring_nf

/-- Blueprint v5:ext:fourier, multiplication for the convolution law of two
independent integer-valued variables. -/
theorem integer_characteristic_convolution (p q : PMF ℤ) (t : ℝ) :
    integerCharacteristic (p.bind (fun i => q.map (fun j => i+j))) t =
      integerCharacteristic p t * integerCharacteristic q t := by
  let castReal : ℤ → ℝ := fun x => x
  have hc : Measurable castReal := measurable_of_countable _
  let _ : IsProbabilityMeasure (p.toMeasure.map castReal) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (q.toMeasure.map castReal) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  simp_rw [integerCharacteristic_eq_charFun]
  have hLaw : (p.bind (fun i => q.map (fun j => i+j))).toMeasure.map castReal =
      ((p.toMeasure.map castReal).prod (q.toMeasure.map castReal)).map
        (fun z : ℝ × ℝ => z.1 + z.2) := by
    rw [integer_sum_pmf_measure, Measure.map_map hc (measurable_of_countable _),
      Measure.map_prod_map _ _ hc hc, Measure.map_map (by fun_prop) (hc.prodMap hc)]
    congr 1
    funext z
    exact Int.cast_add z.1 z.2
  change MeasureTheory.charFun
    ((p.bind (fun i => q.map (fun j => i+j))).toMeasure.map castReal) t = _
  rw [hLaw, ProbabilityTheory.charFun_map_add_prod_eq_mul]
  rfl

/-- Blueprint v5:ext:analytic-implicit, local uniqueness as well as existence.
Applications on a compact interval glue these branches using their established
uniqueness; no paper-specific root property is supplied by this primitive. -/
theorem analytic_implicit_complex (F : ℂ × ℂ → ℂ) (y t : ℂ)
    (hF : AnalyticAt ℂ F (y, t)) (hzero : F (y, t) = 0)
    (hd : deriv (fun u => F (y, u)) t ≠ 0) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ t ∈ V ∧
      ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T U ∧ T y = t ∧ MapsTo T U V ∧
        ∀ y' ∈ U, ∀ t' ∈ V, F (y',t') = 0 ↔ t' = T y' := by
  exact WP.V5.FoundationsOrdinaryReuse.analytic_implicit_complex_proved F y t hF hzero hd

/-- Blueprint v5:ext:fixed-cusps. At every fixed order the coefficients
are polynomials in the number of cusps. The normalization uses the same
positive constant for all cusp counts and truncation orders. -/
theorem fixed_cusp_classical_expansion (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ → Polynomial ℝ,
      (∀ j : ℕ, 1 ≤ j → (c j).natDegree = 2*j) ∧
      ∀ n K : ℕ, ∃ E : ℝ, 0 < E ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
        |volumeModel P g n /
          (C*((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)/Real.sqrt g) -
            (1+∑ j ∈ Finset.Icc 1 K, (c j).eval (n:ℝ)/(g:ℝ)^j)| ≤
              E/(g:ℝ)^(K+1) := by
  choose q hd _ he using WP.HigherOrder.fixedCuspSeries_polynomial P
  let c := fun j : ℕ => Polynomial.C (((2:ℝ)^j)⁻¹) * q j
  refine ⟨(Real.sqrt Real.pi)⁻¹,by positivity,c,?_,?_⟩
  · intro j _
    unfold c
    rw [Polynomial.natDegree_C_mul (by positivity), hd]
  intro n K
  obtain ⟨A,B,b,N,hA,hB,hb,h⟩ := WP.HigherOrder.fixed_cusp_volume_gevrey P n
  let E := A * B^(K+1) * ((K+1).factorial:ℝ)^2
  have hE : 0 < E := by unfold E; positivity
  have ht : Tendsto (fun g : ℕ => b * Real.sqrt (2 * (g:ℝ))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))).const_mul_atTop hb
  obtain ⟨G,hG⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (K:ℝ)))
  refine ⟨E,hE,max 2 (max N G), by omega, ?_⟩
  intro g hg
  have hg' : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have heq : fixedCuspLeadingScale g n =
      (Real.sqrt Real.pi)⁻¹*((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)/Real.sqrt g := by
    rw [fixedCuspLeadingScale,Real.sqrt_mul Real.pi_pos.le]
    ring
  have hsum : Analysis.inversePowerTruncation (WP.HigherOrder.fixedCuspSeries P n) K (2*(g:ℝ)) =
      1 + ∑ j ∈ Finset.Icc 1 K, (c j).eval (n:ℝ)/(g:ℝ)^j := by
    have hr : Finset.range (K+1) = insert 0 (Finset.Icc 1 K) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [Analysis.inversePowerTruncation, hr, Finset.sum_insert (by simp),
      WP.HigherOrder.fixedCuspSeries_zero, pow_zero, div_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, he]
    ring
  rw [← heq, ← hsum]
  apply ((h g (by omega)).2 K (hG g (by omega))).trans
  exact div_le_div_of_nonneg_left hE.le (by positivity)
    (pow_le_pow_left₀ hg'.le (by linarith : (g:ℝ) ≤ 2*g) _)


/-- Blueprint v5:claim:kernel-entire-growth. Exact orders of the actual
factorial-series functions; no assumed growth field is used. -/
theorem actual_kernel_entire_order :
    entireOrder (deriv X) = 1/2 ∧ entireOrder (H 0) = 1/2 ∧
      ∀ Y ∈ Ico (0:ℝ) y₀, entireOrder (K Y) = 1/2 := by
  exact WP.V5.FoundationsEntireOrderProof.actual_kernel_entire_order_proved

/-- Blueprint v5:claim:a-positive-real-zero-product. The zero list is simple,
positive and exhaustive, starting at the actual first positive zero. -/
theorem a_positive_zero_product :
    (∀ z : ℂ, deriv X z = 0 → z.im = 0 ∧ 0 < z.re) ∧
    (∀ z : ℂ, ‖z‖ < y₀ → deriv X z ≠ 0) ∧
    ∃ roots : ℕ → ℝ, StrictMono roots ∧ (∀ j, 0 < roots j) ∧ roots 0 = y₀ ∧
      (∀ z : ℂ, deriv X z = 0 ↔ ∃ j, z = (roots j : ℂ)) ∧
      (∀ j, iteratedDeriv 2 X (roots j) ≠ 0) ∧
      (∀ z : ℂ, HasProd (fun j => 1-z/(roots j:ℂ)) (deriv X z)) := by
  exact WP.V5.FoundationsAProductProof.a_positive_zero_product_proved


/-- Blueprint v5:ext:cauchy-coefficient. Given a common disk and bound, every
fixed polynomial coefficient moment has one bound for the entire index family.
This supplies no common disk or bound for any paper-specific amplitude. -/
theorem cauchy_common_disk_moments {ι : Type*} (f : ι → ℂ → ℂ) (R M : ℝ)
    (hR : 1 < R) (hf : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.closedBall 0 R))
    (hM : ∀ i, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f i z‖ ≤ M) :
    ∀ q : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i : ι,
      Summable (fun n : ℕ => (1+(n:ℝ))^q*‖WP.coeff (f i) n‖) ∧
      (∑' n : ℕ, (1+(n:ℝ))^q*‖WP.coeff (f i) n‖) ≤ C := by
  exact WP.V5.FoundationsOrdinaryReuse.cauchy_common_disk_moments_proved f R M hR hf hM

end WP.V5.Task2.Foundations
