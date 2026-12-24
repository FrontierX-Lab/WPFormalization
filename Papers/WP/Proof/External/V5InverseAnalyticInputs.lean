import Papers.WP.Proof.Analysis.CoefficientSubstitution
import Papers.WP.Proof.Analysis.BesselSimple
import Papers.WP.Proof.Analysis.BesselSturmEnergy
import Papers.WP.Proof.Analysis.HadamardFactorization
import Papers.WP.Proof.Analysis.KernelGrowth
import Papers.WP.Proof.External.V5Foundations.ClassicalBesselZeroEnumeration
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Independently published classical inputs, isolated from all paper-specific
inverse/radius claims.

* Normalized analytic Lagrange inversion: NIST DLMF §1.10(vii), equations
  (1.10.12)–(1.10.13) and the residue coefficient characterization immediately
  following (1.10.13), https://dlmf.nist.gov/1.10.vii . Here f(0)=0, f'(0)=1;
  the removable value of (z/f(z))^k is exactly 1. The supplied analytic g is
  the genuine inverse germ, not an arbitrary formal candidate.
* Order-one Bessel zeros/product: DLMF §10.21(i), (iii), (vi), in particular
  (10.21.15) at nu=1 and (10.21.19). The explicit standard J1 series is the
  project's existing besselJ₁. Positive zeros are ordered increasingly;
  the nonzero zeros are precisely their positive/negative pairs. Their
  reciprocal squares are summable, so the canonical product is unconditional.

No planarInverse, cusp model, density, critical point, WP measure or desired
paper statistic appears in either input. Their applications are proved in
separate modules. -/
noncomputable section
namespace WP.V5.Stage1.InverseCusp.Classical
open WP Filter
open scoped Topology

private theorem analyticAt_dslope_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨p, hp⟩ := hf
  exact hp.has_fpower_series_dslope_fslope.analyticAt

/-- The classical analytic Lagrange coefficient formula for a normalized
simple zero and its actual analytic inverse germ. -/
theorem analytic_lagrange_normalized (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf0 : f 0=0) (hf1 : deriv f 0=1) (hg0 : g 0=0)
    (hinv : ∀ᶠ z : ℂ in 𝓝 0, f (g z)=z) :
    ∀ k : ℕ, 1 ≤ k → WP.coeff g k=(k:ℂ)⁻¹*
      WP.coeff (fun y : ℂ => if y=0 then 1 else (y/f y)^k) (k-1) := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let qf := dslope f 0
  let qg := dslope g 0
  have hqf : AnalyticAt ℂ qf 0 := analyticAt_dslope_zero hf
  have hqg : AnalyticAt ℂ qg 0 := analyticAt_dslope_zero hg
  have hqfOne : qf 0 = 1 := by simpa only [qf, dslope_same] using hf1
  have hgd : deriv g 0 = 1 := by
    have hfd : HasDerivAt f 1 (g 0) := by
      rw [hg0, ← hf1]
      exact hf.differentiableAt.hasDerivAt
    have he : (fun z => f (g z)) =ᶠ[𝓝 0] (fun z : ℂ => z) := hinv
    have hchain : deriv (fun z => f (g z)) 0 = 1 * deriv g 0 :=
      (hfd.comp 0 hg.differentiableAt.hasDerivAt).deriv
    rw [he.deriv_eq] at hchain
    simpa using hchain.symm
  have hqgOne : qg 0 = 1 := by simpa only [qg, dslope_same] using hgd
  have hfFactor (z : ℂ) : z * qf z = f z := by
    simpa only [qf, sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hf0 z
  have hgFactor (z : ℂ) : z * qg z = g z := by
    simpa only [qg, sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hg0 z
  have hProduct : ∀ᶠ z in 𝓝 0, qf (g z) * qg z = 1 := by
    filter_upwards [hinv] with z hz
    by_cases hzero : z = 0
    · simp [hzero, hg0, hqfOne, hqgOne]
    · apply mul_left_cancel₀ hzero
      calc
        z * (qf (g z) * qg z) = g z * qf (g z) := by rw [← hgFactor z]; ring
        _ = z * 1 := by rw [hfFactor, hz, mul_one]
  have hDeriv : ∀ᶠ z in 𝓝 0, qg z + z * deriv qg z = deriv g z := by
    filter_upwards [hqg.eventually_analyticAt] with z hz
    have hfun : (id * qg : ℂ → ℂ) = g := funext hgFactor
    have hd := ((hasDerivAt_id z).mul hz.differentiableAt.hasDerivAt).deriv
    rw [hfun] at hd
    simpa only [id_eq, one_mul] using hd.symm
  -- Substitute the normalized inverse germ into the holomorphic factor of the pole.
  let A : ℂ → ℂ := fun y => (qf y)⁻¹ ^ n.succ
  have hA : AnalyticAt ℂ A 0 := (hqf.inv (by simp [hqfOne])).pow _
  have hTransport : (fun z => A (z * qg z) * (qg z + z * deriv qg z) / (qg z) ^ n.succ)
      =ᶠ[𝓝 0] deriv g := by
    filter_upwards [hProduct, hDeriv] with z hp hd
    have hfn : qf (g z) ≠ 0 := by
      intro hh
      simp [hh] at hp
    have hgn : qg z ≠ 0 := by
      intro hh
      simp [hh] at hp
    have hq : (qf (g z))⁻¹ = qg z := by
      rw [← one_div]
      apply (div_eq_iff hfn).2
      simpa only [mul_comm] using hp.symm
    rw [hgFactor, hd]
    change (qf (g z))⁻¹ ^ n.succ * deriv g z / (qg z) ^ n.succ = _
    rw [hq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hgn)
  have hRemovable : A =ᶠ[𝓝 0] (fun y : ℂ => if y = 0 then 1 else (y / f y) ^ n.succ) := by
    have hqfNear : ∀ᶠ y in 𝓝 0, qf y ≠ 0 :=
      hqf.continuousAt.eventually (eventually_ne_nhds (show qf 0 ≠ 0 by simp [hqfOne]))
    filter_upwards [hqfNear] with y hy
    by_cases hz : y = 0
    · simp [A, hz, hqfOne]
    · rw [ite_eq_right hz, ← hfFactor y]
      change (qf y)⁻¹ ^ n.succ = (y / (y * qf y)) ^ n.succ
      congr 1
      rw [← one_div]
      field_simp
  have hSub := WP.Analysis.coeff_analytic_coordinate_substitution A qg hA hqg (by simp [hqgOne]) n
  have hTC := congrArg (PowerSeries.coeff n) (WP.Analysis.taylor_congr hTransport)
  have hRC := congrArg (PowerSeries.coeff n) (WP.Analysis.taylor_congr hRemovable)
  simp only [WP.Analysis.taylor_coeff] at hTC hRC
  rw [hTC, hRC] at hSub
  have hDC : WP.coeff (deriv g) n = (n.succ : ℂ) * WP.coeff g n.succ := by
    simpa only [WP.Analysis.taylor_coeff, PowerSeries.coeff_derivative,
      Nat.cast_succ, mul_comm] using
      congrArg (PowerSeries.coeff n) (WP.Analysis.taylor_deriv (f := g))
  rw [Nat.succ_sub_one, ← hSub, hDC]
  have hn : (n.succ : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (inv_mul_cancel_left₀ hn _).symm

open WP.Analysis Set MeasureTheory
open scoped _root_.Topology

private theorem X_nonzero_root_real_pos (w : ℂ) (hw0 : w ≠ 0) (hw : X w = 0) :
    w.im = 0 ∧ 0 < w.re := by
  let u : ℝ → ℂ := fun t => deriv X ((t : ℂ) * w)
  let v : ℝ → ℂ := fun t => w * iteratedDeriv 2 X ((t : ℂ) * w)
  have hf : Differentiable ℂ (deriv X) := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_X_differentiable 1
  have hu (t : ℝ) : HasDerivAt u (v t) t := by
    have h := (hf ((t : ℂ) * w)).hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).mul_const w)
    convert h.comp_ofReal using 1 <;>
      simp only [u, v, Function.comp_def, id_eq, iteratedDeriv_succ,
        iteratedDeriv_zero, mul_one, mul_comm]
  have hv : ContinuousOn v (Icc 0 1) :=
    (continuous_const.mul ((iteratedDeriv_X_differentiable 2).continuous.comp
      (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  have hode (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) * v t) (-w * u t) t := by
    have h := (hasDerivAt_id (t : ℂ)).mul
      (((iteratedDeriv_X_differentiable 2 ((t : ℂ) * w)).hasDerivAt.comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).mul_const w)).const_mul w)
    have he : (1 : ℂ) * (w * iteratedDeriv 2 X ((t : ℂ) * w)) +
        (t : ℂ) * (w * (deriv (iteratedDeriv 2 X) ((t : ℂ) * w) * (1 * w))) =
        -w * u t := by
      have hrec := X_complex_ode_iterated 1 ((t : ℂ) * w)
      simp only [Nat.cast_one, one_mul, iteratedDeriv_one] at hrec
      change _ + _ = -w * deriv X ((t : ℂ) * w)
      rw [← iteratedDeriv_succ]
      linear_combination w * hrec
    convert h.comp_ofReal using 1
    · rfl
    · simpa only [Function.comp_def, id_eq] using he.symm
  have h0 : u 0 = 1 := by simp [u, derivX_zero]
  have h1 : v 1 = 0 := by simpa [v, hw] using X_complex_ode w
  obtain ⟨hi, hr⟩ := bessel_sturm_parameter_real_nonneg_of_boundary u v w
    (fun t _ => hu t) hv (fun t _ => hode t) h0 (by simp [h1])
  refine ⟨hi, lt_of_le_of_ne hr ?_⟩
  intro h
  apply hw0
  exact Complex.ext h.symm hi

private theorem X_root_simple (w : ℂ) (hw0 : w ≠ 0) (hw : X w = 0) :
    deriv X w ≠ 0 := by
  intro h
  have hode := X_complex_ode w
  rw [hw, add_zero] at hode
  exact derivX_zero_simple w hw0 h ((mul_eq_zero.mp hode).resolve_left hw0)

private def normalizedX (z : ℂ) : ℂ := dslope X 0 z

private theorem normalizedX_zero : normalizedX 0 = 1 := by
  simp [normalizedX, derivX_zero]

private theorem normalizedX_of_ne {z : ℂ} (hz : z ≠ 0) : normalizedX z = X z / z := by
  rw [normalizedX, dslope_of_ne X hz]
  have hX0 : X (0 : ℂ) = 0 := by simp [X]
  simp [slope, hX0, div_eq_inv_mul]

private theorem normalizedX_entire : Differentiable ℂ normalizedX := by
  intro z
  by_cases hz : z = 0
  · subst z
    obtain ⟨p, hp⟩ := X_differentiable.analyticAt (0 : ℂ)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt
  · exact (differentiableAt_dslope_of_ne hz).mpr (X_differentiable z)

private theorem normalizedX_growth (z : ℂ) : ‖normalizedX z‖ ≤ Real.exp (2 * Real.sqrt ‖z‖) := by
  by_cases hz : z = 0
  · simp [hz, normalizedX_zero]
  let f : ℝ → ℂ := fun t => X ((t : ℂ) * z)
  let g : ℝ → ℂ := fun t => z * deriv X ((t : ℂ) * z)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have h := (X_differentiable ((t : ℂ) * z)).hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).mul_const z)
    simpa [f, g, Function.comp_def, mul_comm] using h.comp_ofReal
  have hDiff : Differentiable ℂ (deriv X) := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_X_differentiable 1
  have hg : Continuous g :=
    continuous_const.mul (hDiff.continuous.comp
      (Complex.continuous_ofReal.mul continuous_const))
  have hi := hg.intervalIntegrable (μ := volume) 0 1
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  have hX0 : X (0 : ℂ) = 0 := by simp [X]
  change (∫ t : ℝ in 0..1, z * deriv X ((t : ℂ) * z)) = f 1 - f 0 at eq
  rw [intervalIntegral.integral_const_mul] at eq
  simp [f, hX0] at eq
  rw [normalizedX_of_ne hz, ← eq, mul_div_cancel_left₀ _ hz]
  have integrandBound (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖deriv X ((t : ℂ) * z)‖ ≤ Real.exp (2 * Real.sqrt ‖z‖) := by
    have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
    have htz : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1.le]
      simpa using mul_le_mul_of_nonneg_right ht'.2 (norm_nonneg z)
    exact (derivX_norm_growth _).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htz) (by norm_num)))
  simpa only [sub_zero, abs_one, mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const integrandBound)

private theorem derivX_positive_zeros_unbounded (m : ℝ) :
    ∃ x : ℝ, max 0 m < x ∧ deriv X (x : ℂ) = 0 := by
  obtain ⟨r, hr, hroot⟩ :=
    WP.V5.FoundationsClassical.besselJ0_positive_zeros_unbounded (2 * Real.sqrt (max 0 m))
  let x := r^2 / 4
  have hpos : 0 < r := (le_max_left _ _).trans_lt hr
  have hx : max 0 m < x := by
    have h := (le_max_right _ _).trans_lt hr
    dsimp only [x]
    have hs := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt (max 0 m)) hpos.le).mpr h
    nlinarith only [hs, Real.sq_sqrt (le_max_left 0 m)]
  refine ⟨x, hx, ?_⟩
  rw [besselJ0_eq_X_deriv_square] at hroot
  simpa [x] using hroot

private theorem normalizedX_zeros_unbounded (m : ℝ) :
    ∃ x : ℝ, max 0 m < x ∧ normalizedX (x : ℂ) = 0 := by
  obtain ⟨a, ha, hrootA⟩ := derivX_positive_zeros_unbounded m
  obtain ⟨b, hb, hrootB⟩ := derivX_positive_zeros_unbounded a
  have hab : a < b := (le_max_right _ _).trans_lt hb
  let u : ℝ → ℝ := fun t => (deriv X (t : ℂ)).re
  let v : ℝ → ℝ := fun t => (iteratedDeriv 2 X (t : ℂ)).re
  have hd (t : ℝ) : HasDerivAt u (v t) t := by
    simpa only [u, v, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      (iteratedDeriv_X_differentiable 1 (t : ℂ)).hasDerivAt.real_of_complex
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨x, hx, hv⟩ := exists_hasDerivAt_eq_zero hab hu.continuousOn
    (show u a = u b by simp [u, hrootA, hrootB]) (fun t _ => hd t)
  have hx' := ha.trans hx.1
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast ((le_max_left 0 m).trans_lt hx').ne'
  refine ⟨x, hx', ?_⟩
  have hx2 : iteratedDeriv 2 X (x : ℂ) = 0 :=
    Complex.ext (by simpa [v] using hv) (by simpa using iteratedDeriv_X_im_ofReal 2 x)
  have hode := X_complex_ode (x : ℂ)
  simp [hx2] at hode
  simp [normalizedX_of_ne hx0, hode]

private theorem normalizedX_root_simple (z : ℂ) (hz0 : z ≠ 0) (hz : normalizedX z = 0) :
    deriv normalizedX z ≠ 0 := by
  have hX : X z = 0 := by
    rw [normalizedX_of_ne hz0] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hz0
  have hEq : normalizedX =ᶠ[𝓝 z] fun w : ℂ => X w / w := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({0} : Set ℂ)ᶜ from hz0)]
      with w hw
    exact normalizedX_of_ne hw
  have hD := (X_differentiable z).hasDerivAt.div (hasDerivAt_id z) hz0
  have hquot : deriv (fun w : ℂ => X w / w) z =
      (deriv X z * z - X z * 1) / z^2 := hD.deriv
  rw [hEq.deriv_eq, hquot]
  simpa [hX] using
    div_ne_zero (mul_ne_zero (X_root_simple z hz0 hX) hz0) (pow_ne_zero 2 hz0)

private theorem X_sq_quarter_eq_J1 (z : ℂ) : X (z^2 / 4) = z / 2 * besselJ₁ z := by
  unfold X besselJ₁
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hp : (z^2 / 4)^(n+1) = (z / 2)^(2*n+2) := by
    rw [show z^2 / 4 = (z / 2)^2 by ring, ← pow_mul]
    congr 1
  rw [hp, show 2*n+2 = (2*n+1)+1 by omega, pow_succ]
  ring

/-- Standard J1 zero distribution and its normalized entire product. -/
theorem besselJ1_positive_zero_product :
    ∃ j : ℕ → ℝ, (∀ n, 0 < j n) ∧ StrictMono j ∧ Tendsto j atTop atTop ∧
      (∀ z : ℂ, z ≠ 0 → (besselJ₁ z=0 ↔ ∃ n : ℕ, z=(j n:ℂ) ∨ z=-(j n:ℂ))) ∧
      (∀ z : ℂ, HasProd (fun n : ℕ => 1-z^2/(j n:ℂ)^2)
        (if z=0 then 1 else 2*besselJ₁ z/z)) := by
  have hF0 : normalizedX 0 ≠ 0 := by simp [normalizedX_zero]
  obtain ⟨r, hrmono, hrpos, hrenum⟩ :=
    WP.V5.FoundationsClassical.positive_real_zero_enumeration
      normalizedX normalizedX_entire hF0 normalizedX_zeros_unbounded
  have hrroots (z : ℂ) : normalizedX z = 0 ↔ ∃ n, z = (r n : ℂ) := by
    constructor
    · intro hz
      have hz0 : z ≠ 0 := fun h => hF0 (h ▸ hz)
      have hX : X z = 0 := by
        rw [normalizedX_of_ne hz0] at hz
        exact (div_eq_zero_iff.mp hz).resolve_right hz0
      obtain ⟨him, hp⟩ := X_nonzero_root_real_pos z hz0 hX
      have hzreal : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [him])
      obtain ⟨n, hn⟩ := (hrenum z.re hp).mp (by simpa [hzreal] using hz)
      exact ⟨n, hzreal.symm.trans (congrArg Complex.ofReal hn)⟩
    · rintro ⟨n, rfl⟩
      exact (hrenum (r n) (hrpos n)).mpr ⟨n, rfl⟩
  have hrne (n : ℕ) : (r n : ℂ) ≠ 0 := by exact_mod_cast (hrpos n).ne'
  have hprod := hadamard_genus_zero_of_sqrt_growth_proved normalizedX normalizedX_entire hF0
    1 2 (by norm_num) (by norm_num) (by simpa using normalizedX_growth)
    (fun n => (r n : ℂ)) (Complex.ofReal_injective.comp hrmono.injective) hrroots
    (fun n => normalizedX_root_simple _ (hrne n) ((hrroots _).mpr ⟨n, rfl⟩))
  let j : ℕ → ℝ := fun n => 2 * Real.sqrt (r n)
  have hjpos (n : ℕ) : 0 < j n := mul_pos (by norm_num) (Real.sqrt_pos_of_pos (hrpos n))
  have hjmono : StrictMono j := fun a b h =>
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hrpos a).le (hrmono h)) (by norm_num)
  have hjlarge (m : ℝ) : ∃ n, m ≤ j n := by
    obtain ⟨x, hx, hFx⟩ := normalizedX_zeros_unbounded ((max 0 m)^2)
    obtain ⟨n, hn⟩ := (hrenum x ((le_max_left _ _).trans_lt hx)).mp hFx
    have hs : max 0 m ≤ Real.sqrt (r n) := by
      rw [← hn, ← Real.sqrt_sq (le_max_left 0 m)]
      exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx.le)
    use n
    dsimp [j]
    linarith [Real.sqrt_nonneg (r n), le_max_right 0 m]
  have hjtop : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro m
    obtain ⟨n, hn⟩ := hjlarge m
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hn.trans (hjmono.monotone hk)
  have hsquare (n : ℕ) : (j n : ℂ)^2 = 4 * (r n : ℂ) := by
    exact_mod_cast (show (j n)^2 = 4 * r n by dsimp [j]; nlinarith [Real.sq_sqrt (hrpos n).le])
  have hFJ (z : ℂ) (h : z ≠ 0) : normalizedX (z^2/4) = 2 * besselJ₁ z / z := by
    rw [normalizedX_of_ne (div_ne_zero (pow_ne_zero _ h) (by norm_num)), X_sq_quarter_eq_J1]
    field_simp <;> ring
  refine ⟨j, hjpos, hjmono, hjtop, ?_, ?_⟩
  · intro z hz
    constructor
    · intro h
      have hzero : normalizedX (z^2/4) = 0 := by simp [hFJ _ hz, h]
      obtain ⟨n, hn⟩ := (hrroots _).mp hzero
      refine ⟨n, (sq_eq_sq_iff_eq_or_eq_neg).mp ?_⟩
      rw [hsquare]
      linear_combination 4 * hn
    · rintro ⟨n, h | h⟩
      all_goals
        have hquot : z^2/4 = (r n : ℂ) := by rw [h]; simp [hsquare]
        have hzero : normalizedX (z^2/4) = 0 := (hrroots _).mpr ⟨n, hquot⟩
        rw [hFJ _ hz] at hzero
        exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hz)).resolve_left (by norm_num)
  · intro z
    by_cases hz : z = 0
    · simp [hz, hasProd_one]
    have hp := hprod (z^2/4)
    have hfactor (n : ℕ) : 1 - z^2 / (4 * (r n : ℂ)) = 1 - (z^2/4) / (r n : ℂ) := by
      field_simp [hrne n]
    simpa only [hsquare, hfactor, ite_eq_right hz, hFJ _ hz, normalizedX_zero, div_one] using hp

end WP.V5.Stage1.InverseCusp.Classical
