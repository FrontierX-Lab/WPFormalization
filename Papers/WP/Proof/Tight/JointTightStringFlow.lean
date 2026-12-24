import Papers.WP.Proof.Tight.JointTightGeneratingSeries
import Papers.WP.Proof.Tight.GeneratingFunctions
import Papers.WP.Proof.Volumes.BoundaryGeneratingIdentification
import Papers.WP.Proof.Volumes.FixedGenusNormalization
import Papers.WP.Proof.Volumes.StringFlowProof
/-! The marked string equation with the external lengths held fixed.
Here q denotes additional protected cusps. The correction for a newly
fillable cusp is an integral over the replacement length of one boundary.
All derivatives are computed on the finite external degree box. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.TightMoments.StringFlow

open Set Filter Finset MeasureTheory PositiveConvolution BoundaryConvolution
open scoped _root_.Topology BigOperators

variable (P : PsiTheory) (g : ℕ) {p : ℕ}

local notation "π₂" => (2 * Real.pi ^ 2 : ℝ)

def powerWeight (L : ℝ) (d : ℕ) : ℝ :=
  (L ^ 2 / (4 * Real.pi ^ 2)) ^ d / (d.factorial : ℝ)

def monomial (L : Fin p → ℝ) (b : Fin p → ℕ) : ℝ :=
  ∏ i, powerWeight (L i) (b i)

def flow (q : ℕ) (L : Fin p → ℝ) (Y : ℝ) : ℝ :=
  externalStringAmplitude P g (fun i n _ => powerWeight (L i) n) q Y

lemma flow_box (q : ℕ) (L : Fin p → ℝ) (Y : ℝ) (B : ℕ) (hB : dimension g (q + p) ≤ B) :
    flow P g q L Y = ∑ b ∈ externalDegreeBox p B,
      externalMarkedAmplitude P g q b Y * monomial L b :=
  externalStringAmplitude_eq_box P g _ q B hB Y

lemma weight_product (L : Fin p → ℝ) (b : Fin p → ℕ) :
    (monomial L b) / (∏ i, (oddFactorial (b i) : ℝ)) =
      ∏ i, L i ^ (2 * b i) / (π₂ ^ (b i) * ((2 * b i + 1).factorial : ℝ)) := by
  rw [monomial, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  calc
    _ = (L i ^ 2 / (4 * Real.pi ^ 2)) ^ (b i) /
        (((b i).factorial : ℝ) * (oddFactorial (b i) : ℝ)) := by rw [powerWeight]; ring
    _ = _ := by rw [boundary_single_weight_normalization, div_pow, ← pow_mul]; ring

lemma flow_zero (L : Fin p → ℝ) (Y : ℝ) :
    flow P g 0 L Y = tightShiftedPolynomial P g p Y L := by
  rw [flow_box P g 0 L Y (dimension g p) (by simp)]
  unfold tightShiftedPolynomial
  symm
  refine (sum_subset (s₂ := externalDegreeBox p (dimension g p)) ?_ ?_).trans ?_
  · intro b hb
    exact (mem_externalDegreeBox p _ b).mpr fun i =>
      (single_le_sum (fun i _ => Nat.zero_le (b i)) (mem_univ i)).trans
        ((mem_degreeTuples_iff g p b).mp hb)
  · intro b _ hn
    have hd := lt_of_not_ge (mt (mem_degreeTuples_iff g p b).mpr hn)
    simp [shifted, List.sum_ofFn, not_le.mpr hd]
  · apply sum_congr rfl
    intro b _
    rw [externalMarkedAmplitude, externalOddWeight_zero_prefix, List.replicate_zero,
      List.nil_append, div_mul_eq_mul_div, mul_div_assoc, weight_product]

lemma flow_protected (q : ℕ) (L : Fin p → ℝ) (Y : ℝ) :
    flow P g q L Y = tightShiftedPolynomial P g (q + p)
      Y (Fin.append (fun _ : Fin q => 0) L) := by
  rw [← flow_zero, flow_box P g 0 _ Y (dimension g (q + p)) (by simp),
    externalDegreeBox_sum_append, sum_eq_single (0 : Fin q → ℕ)]
  · rw [flow_box P g q L Y (dimension g (q + p)) le_rfl]
    apply sum_congr rfl
    intro b _
    have h0 : List.ofFn (0 : Fin q → ℕ) = List.replicate q 0 := List.ofFn_const q 0
    simp [externalMarkedAmplitude, List.ofFn_fin_append, h0, monomial, Fin.prod_univ_add,
      powerWeight]
  · intro d _ hd
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
    apply sum_eq_zero
    intro b _
    rw [monomial, prod_eq_zero (mem_univ (Fin.castAdd p j)) _, mul_zero]
    simp [powerWeight, zero_pow (show d j ≠ 0 from hj)]
  · intro h
    exact (h (by simp)).elim

def raised (L : Fin p → ℝ) (b : Fin p → ℕ) : ℝ :=
  ∑ i, monomial L (Function.update b i (b i + 1))

def correction (q : ℕ) (L : Fin p → ℝ) (Y : ℝ) : ℝ :=
  ∑ b ∈ externalDegreeBox p (dimension g (q + 1 + p)),
    externalMarkedAmplitude P g q b Y * raised L b

lemma flow_hasDerivAt (q : ℕ) (hs : Stable g (q + p)) (L : Fin p → ℝ)
    (Y : ℝ) (ha : a Y ≠ 0) :
    HasDerivAt (flow P g q L)
      (a Y * flow P g (q + 1) L Y - correction P g q L Y) Y := by
  let B := dimension g (q + 1 + p)
  have hd : B = dimension g (q + p) + 1 := by
    unfold B dimension
    unfold Stable at hs
    omega
  have hzero : ∀ b ∈ externalDegreeBox p B, ∀ i, b i = B →
      externalMarkedAmplitude P g q b Y = 0 := by
    intro b _ i hi
    apply externalMarkedAmplitude_excess
    have := single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ i)
    omega
  have he := externalDegreeBox_cancel (fun b => externalMarkedAmplitude P g q b Y)
    (fun i n => powerWeight (L i) n) hzero
  have hc : (∑ b ∈ externalDegreeBox p B, (∑ i, if 0 < b i then
      externalMarkedAmplitude P g q (Function.update b i (b i - 1)) Y else 0) * monomial L b) =
      correction P g q L Y := by
    simpa only [monomial, correction, raised, B, mul_comm] using he
  rw [show flow P g q L = _ from funext fun y => flow_box P g q L y B (by omega),
    flow_box P g (q + 1) L Y B le_rfl]
  have hdv := HasDerivAt.fun_sum (u := externalDegreeBox p B) (fun b _ =>
    (externalMarkedAmplitude_hasDerivAt_stable P g q hs b Y ha).mul_const (monomial L b))
  convert! hdv using 1
  simp only [sub_mul, sum_sub_distrib, hc, mul_assoc, ← mul_sum]

lemma integral_weight (L : ℝ) (d : ℕ) :
    (∫ t in 0..L, t * powerWeight t d) = π₂ * powerWeight L (d + 1) := by
  have h (t : ℝ) : t * powerWeight t d =
      t ^ (2 * d + 1) / ((4 * Real.pi ^ 2) ^ d * (d.factorial : ℝ)) := by
    rw [powerWeight, div_pow, pow_succ t (2 * d), pow_mul]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero, powerWeight,
    Nat.factorial_succ, div_pow, ← pow_mul, pow_succ (4 * Real.pi ^ 2)]
  push_cast
  rw [show 2 * d + 1 + 1 = 2 * (d + 1) by omega]
  field_simp
  ring

lemma monomial_split (L : Fin p → ℝ) (b : Fin p → ℕ) (i : Fin p) (d : ℕ) (t : ℝ) :
    monomial (Function.update L i t) (Function.update b i d) =
      powerWeight t d * ∏ j ∈ univ.erase i, powerWeight (L j) (b j) := by
  rw [monomial, ← mul_prod_erase _ _ (mem_univ i), Function.update_self, Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1, Function.update_of_ne (mem_erase.mp hj).1]

lemma monomial_replace (L : Fin p → ℝ) (b : Fin p → ℕ) (i : Fin p) (t : ℝ) :
    monomial (Function.update L i t) b =
      powerWeight t (b i) * ∏ j ∈ univ.erase i, powerWeight (L j) (b j) := by
  simpa only [Function.update_eq_self] using monomial_split L b i (b i) t

lemma integral_monomial (L : Fin p → ℝ) (b : Fin p → ℕ) (i : Fin p) :
    (∫ t in 0..L i, t * monomial (Function.update L i t) b) =
      π₂ * monomial L (Function.update b i (b i + 1)) := by
  have he := monomial_split L b i (b i + 1) (L i)
  rw [Function.update_eq_self] at he
  simp_rw [monomial_replace, ← mul_assoc]
  rw [intervalIntegral.integral_mul_const, integral_weight, he, mul_assoc]

lemma integral_sum (L : Fin p → ℝ) (s : Finset (Fin p → ℕ)) (u : (Fin p → ℕ) → ℝ) :
    (∑ i, ∫ t in 0..L i, t * ∑ b ∈ s, u b * monomial (Function.update L i t) b) =
      π₂ * ∑ b ∈ s, u b * raised L b := by
  have he (i : Fin p) :
      (∫ t in 0..L i, t * ∑ b ∈ s, u b * monomial (Function.update L i t) b) =
        ∑ b ∈ s, π₂ * (u b * monomial L (Function.update b i (b i + 1))) := by
    simp_rw [mul_sum, mul_left_comm _ (u _)]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro b _
      rw [intervalIntegral.integral_const_mul, integral_monomial, mul_left_comm]
    · intro b _
      apply Continuous.intervalIntegrable
      simp_rw [monomial_replace, powerWeight]
      fun_prop
  simp_rw [he, raised, mul_sum]
  rw [sum_comm]

def egf (q : ℕ) (L : Fin p → ℝ) (x : ℝ) : ℝ :=
  flow P g q L (inverseY x)

def loss (q : ℕ) (L : Fin p → ℝ) (x : ℝ) : ℝ :=
  correction P g q L (inverseY x)

def jet (k : ℕ) (f : ℝ → ℝ) : ℝ := iteratedDeriv k f 0

lemma inv_analytic : AnalyticAt ℝ inverseY 0 :=
  Analysis.inverseY_analyticAt_interior 0 ⟨le_rfl, Analysis.xCritical_pos_parameter⟩

lemma amplitude_analytic (q : ℕ) (b : Fin p → ℕ) :
    AnalyticAt ℝ (fun x => externalMarkedAmplitude P g q b (inverseY x)) 0 := by
  have hy := (inverseY_branch 0 ⟨le_rfl, Analysis.xCritical_pos_parameter⟩).1
  exact (externalMarkedAmplitude_analyticAt P g q b _ (a_pos _ hy).ne').comp inv_analytic

lemma egf_analytic (q : ℕ) (L : Fin p → ℝ) : AnalyticAt ℝ (egf P g q L) 0 := by
  unfold egf flow externalStringAmplitude
  apply Finset.analyticAt_fun_sum
  intro b _
  exact (amplitude_analytic P g q b).mul analyticAt_const

lemma loss_analytic (q : ℕ) (L : Fin p → ℝ) : AnalyticAt ℝ (loss P g q L) 0 := by
  unfold loss correction
  apply Finset.analyticAt_fun_sum
  intro b _
  exact (amplitude_analytic P g q b).mul analyticAt_const

lemma jet_amplitude_sum (k q : ℕ) (s : Finset (Fin p → ℕ)) (u : (Fin p → ℕ) → ℝ) :
    jet k (fun x => ∑ b ∈ s, externalMarkedAmplitude P g q b (inverseY x) * u b) =
      ∑ b ∈ s, jet k (fun x => externalMarkedAmplitude P g q b (inverseY x)) * u b := by
  unfold jet
  rw [iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_mul_const_field]
  · intro b _
    exact ((amplitude_analytic P g q b).mul analyticAt_const).contDiffAt

lemma jet_egf_box (k q B : ℕ) (hB : dimension g (q + p) ≤ B) (L : Fin p → ℝ) :
    jet k (egf P g q L) = ∑ b ∈ externalDegreeBox p B,
      jet k (fun x => externalMarkedAmplitude P g q b (inverseY x)) * monomial L b := by
  rw [show egf P g q L = _ from funext fun x => flow_box P g q L (inverseY x) B hB]
  exact jet_amplitude_sum P g k q _ (monomial L)

lemma integral_jet (k q : ℕ) (L : Fin p → ℝ) :
    (∑ i, ∫ t in 0..L i, t * jet k (egf P g q (Function.update L i t))) =
      π₂ * jet k (loss P g q L) := by
  let B := dimension g (q + 1 + p)
  have hB : dimension g (q + p) ≤ B := by unfold B dimension; omega
  simp_rw [jet_egf_box P g k q B hB]
  unfold loss correction
  rw [jet_amplitude_sum P g k q _ (raised L)]
  exact integral_sum L (externalDegreeBox p B)
    (fun b => jet k (fun x => externalMarkedAmplitude P g q b (inverseY x)))

lemma egf_deriv_germ (q : ℕ) (hs : Stable g (q + p)) (L : Fin p → ℝ) :
    deriv (egf P g q L) =ᶠ[𝓝 0]
      fun x => egf P g (q + 1) L x - deriv inverseY x * loss P g q L x := by
  have he := Analysis.inverseY_hasDerivAt_eventually_of_lt 0 y₀_pos
  rw [XR_zero] at he
  filter_upwards [he] with x hx
  have hd := ((flow_hasDerivAt P g q hs L (inverseY x) hx.1).comp x hx.2).deriv
  rw [hx.2.deriv]
  unfold egf loss
  rw [show (fun y => flow P g q L (inverseY y)) = flow P g q L ∘ inverseY from rfl, hd]
  field_simp [hx.1]

lemma jet_recurrence (k q : ℕ) (hs : Stable g (q + p)) (L : Fin p → ℝ) :
    jet (k + 1) (egf P g q L) = jet k (egf P g (q + 1) L) -
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * jet j (deriv inverseY) *
        jet (k - j) (loss P g q L) := by
  have ha := loss_analytic P g q L
  unfold jet
  rw [iteratedDeriv_succ', (egf_deriv_germ P g q hs L).iteratedDeriv_eq,
    iteratedDeriv_fun_sub (g := fun x => deriv inverseY x * loss P g q L x)
      (egf_analytic P g (q + 1) L).contDiffAt
      (inv_analytic.deriv.mul ha).contDiffAt,
    iteratedDeriv_fun_mul inv_analytic.deriv.contDiffAt ha.contDiffAt]

lemma jet_real_complex (k : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jet k (fun x : ℝ => (f x).re) = (iteratedDeriv k f 0).re := by
  induction k generalizing f with
  | zero => simp [jet]
  | succ k ih =>
    have he : deriv (fun x : ℝ => (f x).re) =ᶠ[𝓝 0] fun x => (deriv f x).re := by
      have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt
          (x := (0 : ℝ)) |>.tendsto
      filter_upwards [ht.eventually hf.eventually_analyticAt] with x hx
      exact hx.differentiableAt.hasDerivAt.real_of_complex.deriv
    unfold jet
    rw [iteratedDeriv_succ', iteratedDeriv_succ', he.iteratedDeriv_eq]
    exact ih hf.deriv

lemma jet_from_coeff (k : ℕ) {f : ℂ → ℂ} {u : ℝ → ℝ} (hf : AnalyticAt ℂ f 0)
    (hu : AnalyticAt ℝ u 0) (he : ∀ x ∈ Ico 0 xCritical, u x = (f x).re) :
    jet k u = (k.factorial : ℝ) * realCoeff f k := by
  have hf' : AnalyticAt ℂ f (↑(0 : ℝ)) := by rwa [Complex.ofReal_zero]
  have he' : u =ᶠ[𝓝 0] fun x => (f x).re := by
    apply (hu.frequently_eq_iff_eventually_eq hf'.re_ofReal).mp
    apply Filter.Frequently.filter_mono _ (nhdsGT_le_nhdsNE (0 : ℝ))
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Analysis.xCritical_pos_parameter)] with x hx hx'
    exact he x ⟨le_of_lt hx, hx'⟩
  calc
    jet k u = jet k (fun x : ℝ => (f x).re) := he'.iteratedDeriv_eq k
    _ = _ := by
      rw [jet_real_complex k hf, realCoeff, coeff, ← Complex.ofReal_natCast,
        Complex.div_ofReal_re]
      field_simp

lemma jet_moment (k : ℕ) (L : Fin p → ℝ) :
    jet k (egf P g 0 L) = (k.factorial : ℝ) * realCoeff (momentTightG P g p L) k := by
  apply jet_from_coeff k (momentTightG_analyticAt P g p L 0 (by
    rw [norm_zero]; exact Analysis.xCritical_pos_parameter)) (egf_analytic P g 0 L)
  intro x hx
  rw [egf, flow_zero, momentTightG_ofReal P g p L x hx, Complex.ofReal_re]

lemma jet_planar (j : ℕ) :
    jet j (deriv inverseY) = volumeModel P 0 (j + 3) / π₂ ^ j := by
  have hf := Phi_analyticAt_open_disk P 0 0 (by
    rw [norm_zero]; exact Analysis.xCritical_pos_parameter)
  have hd : AnalyticAt ℂ (iteratedDeriv 3 (Phi P 0)) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact hf.iterated_deriv 3
  have hh (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
      deriv inverseY x = (iteratedDeriv 3 (Phi P 0) x).re := by
    rw [(Analysis.inverseY_hasDerivAt_interior x hx).deriv, planarThird_ofReal P x hx]
    norm_cast
  rw [jet_from_coeff j hd inv_analytic.deriv hh, FixedGenus.derivative_coefficient_volume,
    show dimension 0 (j + 3) = j by unfold dimension; omega]
  field_simp

def physical (k : ℕ) (L : Fin p → ℝ) : ℝ :=
  π₂ ^ (dimension g p + k) * jet k (egf P g 0 L)

theorem physical_coefficient (k : ℕ) (L : Fin p → ℝ) :
    physical P g k L = π₂ ^ (dimension g p + k) *
      ((k.factorial : ℝ) * realCoeff (momentTightG P g p L) k) := by
  rw [physical, jet_moment]

theorem physical_zero (L : Fin p → ℝ) :
    physical P g 0 L = boundaryVolumeModel P g p L := by
  rw [physical, add_zero, jet, iteratedDeriv_zero, egf, Analysis.inverseY_zero_value, flow_zero]
  unfold tightShiftedPolynomial boundaryVolumeModel
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have h := boundary_polynomial_term_normalization P g p L b hb
  change _ = _ * monomial L b at h
  rw [div_mul_eq_mul_div, mul_div_assoc (shifted P g (List.ofFn b) 0), weight_product] at h
  change _ = mixedBracket P g (List.ofFn b) * boundaryDegreeWeight p L b
  rw [← h]
  field_simp

lemma physical_integral (k : ℕ) (L : Fin p → ℝ) :
    (∑ i, ∫ t in 0..L i, t * physical P g k (Function.update L i t)) =
      π₂ ^ (dimension g p + k) * (π₂ * jet k (loss P g 0 L)) := by
  simp_rw [physical, mul_left_comm _ (π₂ ^ (dimension g p + k)),
    intervalIntegral.integral_const_mul, ← mul_sum, integral_jet]

lemma physical_prefix (k : ℕ) (hs : Stable g p) (L : Fin p → ℝ) :
    physical P g k (Fin.append (fun _ : Fin 1 => 0) L) =
      π₂ ^ (dimension g p + (k + 1)) * jet k (egf P g 1 L) := by
  have hd : dimension g (1 + p) + k = dimension g p + (k + 1) := by
    unfold dimension
    unfold Stable at hs
    omega
  rw [physical, hd]
  apply congrArg (fun f => π₂ ^ (dimension g p + (k + 1)) * jet k f)
  funext x
  rw [egf, egf, flow_zero, flow_protected P g 1]

lemma physical_defect (k j : ℕ) (hj : j ≤ k) (L : Fin p → ℝ) :
    (k.choose j : ℝ) * volumeModel P 0 (j + 3) *
      (∑ i, ∫ t in 0..L i, t * physical P g (k - j) (Function.update L i t)) =
      π₂ ^ (dimension g p + (k + 1)) * ((k.choose j : ℝ) * jet j (deriv inverseY) *
        jet (k - j) (loss P g 0 L)) := by
  rw [physical_integral, jet_planar P j,
    show dimension g p + (k + 1) = dimension g p + (k - j) + j + 1 by omega,
    pow_succ π₂ (dimension g p + (k - j) + j), pow_add _ _ j]
  field_simp

/-- Reclassifying one cusp as protected changes the coefficient by a
finite sum of integrals over replacement boundary lengths. -/
theorem physical_succ (k : ℕ) (hs : Stable g p) (L : Fin p → ℝ) :
    physical P g (k + 1) L =
      physical P g k (Fin.append (fun _ : Fin 1 => 0) L) -
        ∑ j ∈ range (k + 1), (k.choose j : ℝ) * volumeModel P 0 (j + 3) *
          (∑ i, ∫ t in 0..L i, t * physical P g (k - j) (Function.update L i t)) := by
  rw [physical_prefix P g k hs, physical, jet_recurrence P g k 0 (by simpa using hs),
    mul_sub, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  exact (physical_defect P g k j (Nat.le_of_lt_succ (mem_range.mp hj)) L).symm

variable (V : (p : ℕ) → ℕ → (Fin p → ℝ) → ℝ)

/-- Finite geometric cutting identity. There are no infinite series,
moments, transforms, or unknown analytic factors in this condition. -/
def CuspCut (k : ℕ) (L : Fin p → ℝ) : Prop :=
  V p (k + 1) L = V (1 + p) k (Fin.append (fun _ : Fin 1 => 0) L) -
    ∑ j ∈ range (k + 1), (k.choose j : ℝ) * volumeModel P 0 (j + 3) *
      (∑ i, ∫ t in 0..L i, t * V p (k - j) (Function.update L i t))

/-- An identity in physical variables for one additional cusp, on tuples
with at least one positive protected length. -/
def CutsThrough (N : ℕ) : Prop :=
  ∀ p k : ℕ, p + k + 1 ≤ N → Stable g p → ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) →
    (∃ i, 0 < L i) → CuspCut P V k L

def BaseThrough (N : ℕ) : Prop :=
  ∀ p : ℕ, p ≤ N → Stable g p → ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) →
    (∃ i, 0 < L i) → V p 0 L = boundaryVolumeModel P g p L

lemma prefix_nonneg (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ∀ i, 0 ≤ Fin.append (fun _ : Fin 1 => 0) L i := by
  intro i
  refine Fin.addCases (m := 1) (n := p) ?_ ?_ i
  · intro j
    rw [Fin.append_left]
  · intro j
    rw [Fin.append_right]
    exact hL j

lemma prefix_pos (L : Fin p → ℝ) (hp : ∃ i, 0 < L i) :
    ∃ i, 0 < Fin.append (fun _ : Fin 1 => 0) L i := by
  obtain ⟨i, hi⟩ := hp
  refine ⟨Fin.natAdd 1 i, ?_⟩
  rwa [Fin.append_right]

lemma replace_nonneg (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (i : Fin p)
    (t : ℝ) (ht : 0 ≤ t) : ∀ j, 0 ≤ Function.update L i t j := by
  intro j
  by_cases h : j = i
  · subst j
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hL j

theorem cuts_unique {N : ℕ} (h₀ : BaseThrough P g V N) (hc : CutsThrough P g V N)
    (k : ℕ) (hk : p + k ≤ N) (hs : Stable g p) (L : Fin p → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hp : ∃ i, 0 < L i) : V p k L = physical P g k L := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    cases k with
    | zero => rw [h₀ p (by omega) hs L hL hp, physical_zero]
    | succ k =>
      have he := hc p k (by omega) hs L hL hp
      unfold CuspCut at he
      rw [he, physical_succ P g k hs, ih k (by omega) (by omega : 1 + p + k ≤ N)
        (by unfold Stable at *; omega) _ (prefix_nonneg L hL) (prefix_pos L hp)]
      congr 1
      apply sum_congr rfl
      intro j _
      congr 1
      apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_of_le (hL i), intervalIntegral.integral_of_le (hL i)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only
      rw [ih (k - j) (by omega) (by omega : p + (k - j) ≤ N) hs _
        (replace_nonneg L hL i t ht.1.le) ⟨i, by rw [Function.update_self]; exact ht.1⟩]

theorem coefficient_from_cuts {N : ℕ} (h₀ : BaseThrough P g V N) (hc : CutsThrough P g V N)
    (k : ℕ) (hk : p + k ≤ N) (hs : Stable g p) (L : Fin p → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hp : ∃ i, 0 < L i) :
    V p k L / (π₂ ^ (dimension g p + k) * (k.factorial : ℝ)) =
      realCoeff (momentTightG P g p L) k := by
  rw [cuts_unique P g V h₀ hc k hk hs L hL hp, physical_coefficient]
  field_simp

open External
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

def jointVolume (p k : ℕ) (L : Fin p → ℝ) : ℝ :=
  tightVolume jointTightRegions g p k L (fun _ => 0)

theorem joint_base (N : ℕ) : BaseThrough jointTheory g (jointVolume g) N := by
  intro p _ hs L hL _
  rw [jointVolume, joint_unfilled_volume]
  exact Geometry.wpVolume_eq_boundaryVolumeModel jointTheory jointGeometry g p L hs hL

theorem joint_coefficient (k : ℕ) (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hc : CutsThrough jointTheory g (jointVolume g) (p + k)) :
    tightVolume jointTightRegions g p k L (fun _ => 0) /
      (π₂ ^ (dimension g p + k) * (k.factorial : ℝ)) =
      realCoeff (momentTightG jointTheory g p L) k := by
  by_cases hp : ∃ i, 0 < L i
  · exact coefficient_from_cuts jointTheory g (jointVolume g) (joint_base g _) hc k
      le_rfl hs L hL hp
  · have hzero : L = 0 := by
      funext i
      exact le_antisymm (le_of_not_gt (fun hi => hp ⟨i, hi⟩)) (hL i)
    subst L
    exact joint_normalized_cusp_coefficient g p k hs

theorem joint_insertion (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hc : ∀ N, CutsThrough jointTheory g (jointVolume g) N)
    (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    tightGeneratingFunction jointTightRegions g p L (XR Y) =
      tightShiftedPolynomial jointTheory g p Y L := by
  apply joint_insertion_of_nonzero_coefficients g p hs L hL _ Y hY
  intro _ k _
  exact joint_coefficient g k hs L hL (hc _)

end WP.TightMoments.StringFlow

end
