import Papers.WP.Proof.Volumes.PlanarRemainder
import Papers.WP.Proof.Volumes.FixedGenusPuiseux
import Papers.WP.Proof.Volumes.BoundaryCoefficientIdentification
import Papers.WP.Proof.Analysis.BoundaryFactorSeries

/-! The finite analytic numerator of actual boundary insertion at fixed genus. -/

noncomputable section
open Set Filter
open scoped Topology
namespace WP.FixedGenus
open WP.BoundaryConvolution WP.Analysis

private lemma sum_backgrounds_le (m : ℕ) (l : Fin m → ℕ) (hl : l ∈ backgrounds m) :
    (∑ i, l i) ≤ m := by
  calc
    (∑ i, l i) ≤ ∑ i, (i.val + 1) * l i :=
      Finset.sum_le_sum fun i _ => by nlinarith [Nat.zero_le i.val]
    _ = m := (mem_backgrounds_iff m l).mp hl

/-- The powers of the critical derivative clear the original finite denominator. -/
def shiftedNumerator (P : PsiTheory) (g : ℕ) (d : List ℕ) (z : ℂ) : ℂ :=
  (externalOddWeight d : ℂ) * ∑ l ∈ backgrounds (deficit g d),
    (pure P g (d ++ backgroundDegrees l) : ℂ) *
      (∏ i : Fin (deficit g d),
        (-iteratedDeriv (i.val + 2) X z) ^ (l i) / (l i).factorial) *
      deriv X z ^ (deficit g d - ∑ i, l i)

lemma shiftedNumerator_analytic (P : PsiTheory) (g : ℕ) (d : List ℕ) (z : ℂ) :
    AnalyticAt ℂ (shiftedNumerator P g d) z := by
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro l hl
  apply AnalyticAt.mul
  · apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro i hi
    exact (((iteratedDeriv_X_differentiable _).analyticAt z).neg.pow _).div_const
  · exact (X_differentiable.analyticAt z).deriv.pow _

lemma shiftedNumerator_ofReal (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length) (Y : ℝ) (ha : a Y ≠ 0) :
    shiftedNumerator P g d (Y : ℂ) =
      ((a Y ^ (complexity g d.length + deficit g d) * shifted P g d Y : ℝ) : ℂ) := by
  have hjet (k : ℕ) : iteratedDeriv k X (Y : ℂ) =
      ((iteratedDeriv k X (Y : ℂ)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [iteratedDeriv_X_im_ofReal]
  have haC : (a Y : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [shifted, ite_eq_left ⟨hs, hd⟩]
  unfold shiftedNumerator externalOddWeight
  simp only [Finset.mul_sum, ← mul_assoc]
  push_cast
  apply Finset.sum_congr rfl
  intro l hl
  have hsum := sum_backgrounds_le _ l hl
  have he : complexity g d.length + deficit g d =
      (deficit g d - ∑ i, l i) + (complexity g d.length + ∑ i, l i) := by omega
  simp only [← hjet, derivX_ofReal]
  rw [he, pow_add]
  field_simp

/-- The genuine finite marked insertion with its common pole removed. The
constant-degree term is written with the existing unmarked numerator. -/
def boundaryNumerator (P : PsiTheory) (g p : ℕ) (L : Fin p → ℝ) (z : ℂ) : ℂ :=
  ∑ b ∈ degreeTuples g p,
    (if b = 0 then numerator P g p z else
      deriv X z ^ (∑ i, b i) * shiftedNumerator P g (List.ofFn b) z) *
        ∏ i, (oddFactorial (b i) : ℂ)⁻¹ * translationWeight (lengthTime (L i)) (b i) z

lemma boundaryNumerator_analytic (P : PsiTheory) (g p : ℕ) (L : Fin p → ℝ) (z : ℂ) :
    AnalyticAt ℂ (boundaryNumerator P g p L) z := by
  apply Finset.analyticAt_fun_sum
  intro b hb
  apply AnalyticAt.mul
  · split_ifs
    · exact numerator_analytic P g p z
    · exact ((X_differentiable.analyticAt z).deriv.pow _).mul (shiftedNumerator_analytic P g _ z)
  · apply Finset.analyticAt_fun_prod
    intro i hi
    exact analyticAt_const.mul (translationWeight_analyticAt _ _ z)

private lemma translationWeight_zero_critical (L : ℝ) :
    translationWeight (lengthTime L) 0 (y₀ : ℂ) = (boundaryFactor y₀ L : ℂ) := by
  simp only [translationWeight, pow_zero, one_mul]
  rw [← Complex.ofReal_mul, translationKernel_ofReal, (boundary_factor_endpoints L).2]
  congr 1
  have he : (Real.sqrt y₀ : ℂ) * (L : ℂ) / Real.pi =
      ((L / Real.pi * Real.sqrt y₀ : ℝ) : ℂ) := by push_cast; ring
  rw [he, boundary_I₀_translation L y₀ y₀_pos.le]
  rfl

/-- At the critical parameter exactly the degree-zero boundary term survives. -/
lemma boundaryNumerator_critical (P : PsiTheory) (g p : ℕ) (L : Fin p → ℝ) :
    boundaryNumerator P g p L (y₀ : ℂ) =
      numerator P g p (y₀ : ℂ) * (∏ i, boundaryFactor y₀ (L i) : ℝ) := by
  classical
  unfold boundaryNumerator
  rw [Finset.sum_eq_single 0]
  · simp only [ite_true, Pi.zero_apply, show oddFactorial 0 = 1 by simp [oddFactorial],
      Nat.cast_one, inv_one, one_mul, translationWeight_zero_critical, Complex.ofReal_prod]
  · intro b hb hn
    have hsum : (∑ i, b i) ≠ 0 := by
      intro hzero
      apply hn
      funext i
      have hi : b i ≤ ∑ j, b j := Finset.single_le_sum
        (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i)
      rw [hzero] at hi
      simpa using hi
    simp [hn, derivX_y₀_zero, zero_pow hsum]
  · intro h
    exact (h ((mem_degreeTuples_iff g p (0 : Fin p → ℕ)).2 (by simp))).elim

/-- The entire numerator uses the same coefficient-generating function on the
physical real branch of the inverse. -/
lemma boundaryNumerator_real (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (L : Fin p → ℝ) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    boundaryNumerator P g p L (inverseY x : ℂ) =
      deriv X (inverseY x : ℂ) ^ (complexity g p + dimension g p) * boundaryG P g p L x := by
  let Y := inverseY x
  have hY := (inverseY_branch x hx).1
  have ha : a Y ≠ 0 := (a_pos _ hY).ne'
  have haC : (a Y : ℂ) ≠ 0 := by exact_mod_cast ha
  have hxnorm : ‖(x : ℂ)‖ < xCritical := by
    simpa [Complex.norm_real, abs_of_nonneg hx.1] using hx.2
  rw [boundaryG, universalV_inverse_identity P x hxnorm, PositiveConvolution.planarInverse_ofReal P x hx]
  change boundaryNumerator P g p L (Y : ℂ) =
    deriv X (Y : ℂ) ^ (complexity g p + dimension g p) *
      ((deriv X (Y : ℂ))⁻¹ ^ complexity g p * boundaryR P g p L x)
  rw [derivX_ofReal, pow_add]
  have hcancel (F : ℂ) :
      (a Y : ℂ)^complexity g p * (a Y : ℂ)^dimension g p *
        ((a Y : ℂ)⁻¹ ^ complexity g p * F) = (a Y : ℂ)^dimension g p * F := by
    rw [inv_pow]
    field_simp
  rw [hcancel]
  unfold boundaryNumerator boundaryR
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hab := externalAmplitude_ofReal P g (List.ofFn b) (by simpa using hp)
    (by simpa using hs) x hx
  rw [← mul_assoc, hab, PositiveConvolution.planarInverse_ofReal P x hx]
  congr 1
  simp only [List.length_ofFn]
  by_cases hb0 : b = 0
  · subst b
    rw [ite_eq_left rfl, numerator_ofReal P g p hs Y ha]
    have hzero : List.ofFn (0 : Fin p → ℕ) = List.replicate p 0 := List.ofFn_const p 0
    rw [hzero]
    push_cast
    rw [pow_add]
    ring
  · rw [ite_eq_right hb0, derivX_ofReal]
    have hdegree : (∑ i, b i) ≤ dimension g p := (mem_degreeTuples_iff g p b).mp hb
    have hd : (List.ofFn b).sum ≤ dimension g (List.ofFn b).length := by simpa only [List.sum_ofFn, List.length_ofFn] using hdegree
    rw [shiftedNumerator_ofReal P g (List.ofFn b) (by simpa using hs) hd Y ha]
    simp only [deficit, List.sum_ofFn, List.length_ofFn]
    push_cast
    calc
      _ = (a Y : ℂ)^((∑ i, b i) + (complexity g p + (dimension g p - ∑ i, b i))) *
          (shifted P g (List.ofFn b) Y : ℂ) := by rw [pow_add]; ring
      _ = _ := by
        rw [show (∑ i, b i) + (complexity g p + (dimension g p - ∑ i, b i)) =
          dimension g p + complexity g p by omega, pow_add]
        ring

/-- This is an equality of the actual analytic functions on the cusp disk. -/
lemma boundaryNumerator_disk (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (L : Fin p → ℝ) (z : ℂ) (hz : ‖z‖ < xCritical) :
    boundaryNumerator P g p L (PositiveConvolution.planarInverse P z) =
      (deriv X (PositiveConvolution.planarInverse P z)) ^ (complexity g p + dimension g p) *
        boundaryG P g p L z := by
  let F := fun w => boundaryNumerator P g p L (PositiveConvolution.planarInverse P w)
  let H := fun w => (deriv X (PositiveConvolution.planarInverse P w)) ^ (complexity g p + dimension g p) *
    boundaryG P g p L w
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 xCritical) := by
    intro w hw
    exact (boundaryNumerator_analytic P g p L _).comp
      (PositiveConvolution.planarInverse_analyticAt P w (by simpa using hw))
  have hH : AnalyticOnNhd ℂ H (Metric.ball 0 xCritical) := by
    intro w hw
    have hn : ‖w‖ < xCritical := by simpa using hw
    apply AnalyticAt.mul _ (boundaryG_analyticAt P g p L w hn)
    exact (((X_differentiable.analyticAt _).deriv).comp
      (PositiveConvolution.planarInverse_analyticAt P w hn)).pow _
  have hc : xCritical / 2 ∈ Ioo (0 : ℝ) xCritical :=
    ⟨half_pos critical_x_pos, half_lt_self critical_x_pos⟩
  have he := complex_identity_of_real_germ F H _ (xCritical / 2) hF hH
    (convex_ball (0 : ℂ) xCritical).isPreconnected
    (by simpa [abs_of_pos critical_x_pos] using hc.2) (by
      filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
      have hx' : x ∈ Ico (0 : ℝ) xCritical := ⟨hx.1.le, hx.2⟩
      dsimp [F, H]
      rw [PositiveConvolution.planarInverse_ofReal P x hx']
      exact boundaryNumerator_real P g p hp hs L x hx')
  exact he (by simpa using hz)

/-- Pull the exact boundary numerator through the same square-root fold as
the cusp amplitude. -/
def boundaryCriticalAmplitude (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (L : Fin p → ℝ) (t : ℂ) : ℂ :=
  boundaryNumerator P g p L ((y₀ : ℂ) - d.D t) *
    ((d.c : ℂ)⁻¹ * d.Ξ t) ^ (complexity g p + dimension g p)

lemma boundaryCriticalAmplitude_analytic (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (L : Fin p → ℝ) : AnalyticAt ℂ (boundaryCriticalAmplitude d P g p L) 0 :=
  ((boundaryNumerator_analytic P g p L _).comp (analyticAt_const.sub d.D_analytic)).mul
    ((analyticAt_const.mul d.Xi_analytic).pow _)

lemma boundaryCriticalAmplitude_zero (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (L : Fin p → ℝ) :
    boundaryCriticalAmplitude d P g p L 0 =
      criticalAmplitude d P g p 0 * (∏ i, boundaryFactor y₀ (L i) : ℝ) := by
  simp only [boundaryCriticalAmplitude, criticalAmplitude, d.D_zero, sub_zero,
    boundaryNumerator_critical]
  ring

lemma boundary_real_puiseux (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p) (L : Fin p → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((Real.sqrt ε : ℝ) : ℂ) ^ (complexity g p + dimension g p) *
        boundaryG P g p L ((xCritical * (1 - ε) : ℝ) : ℂ) =
          boundaryCriticalAmplitude d P g p L ((Real.sqrt ε : ℝ) : ℂ) := by
  have ht : Tendsto (fun ε : ℝ => ((Real.sqrt ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ => ((Real.sqrt ε : ℝ) : ℂ)) 0 := by fun_prop
    simpa only [Real.sqrt_zero, Complex.ofReal_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlt, d.inverseY_coordinate, ht.eventually d.residue_identity]
    with ε hε hεlt hcoord hres
  have hpε : 0 < ε := hε
  let x := xCritical * (1 - ε)
  let t : ℂ := ((Real.sqrt ε : ℝ) : ℂ)
  have hx : x ∈ Ico (0 : ℝ) xCritical := by
    constructor
    · exact (mul_pos critical_x_pos (sub_pos.mpr hεlt)).le
    · dsimp [x]
      nlinarith [critical_x_pos]
  have htn : t ≠ 0 := by dsimp [t]; exact_mod_cast (Real.sqrt_pos.mpr hpε).ne'
  have hDY : (y₀ : ℂ) - d.D t = (inverseY x : ℂ) := by
    dsimp [t]
    rw [hcoord]
    push_cast
    ring
  have he : deriv X (inverseY x : ℂ) * ((d.c : ℂ)⁻¹ * d.Ξ t) = t := by
    have hraw := hres htn
    change deriv X ((y₀ : ℂ) - d.D t) * ((d.c : ℂ)⁻¹ * d.Ξ t / t) = 1 at hraw
    rw [hDY] at hraw
    have hdiv : deriv X (inverseY x : ℂ) * ((d.c : ℂ)⁻¹ * d.Ξ t) / t = 1 := by
      simpa only [mul_div_assoc] using hraw
    simpa only [one_mul] using (div_eq_iff htn).mp hdiv
  have heK := congrArg (fun w : ℂ => w ^ (complexity g p + dimension g p)) he
  rw [mul_pow] at heK
  change t ^ (complexity g p + dimension g p) * boundaryG P g p L (x : ℂ) = _
  dsimp only [boundaryCriticalAmplitude]
  rw [hDY, boundaryNumerator_real P g p hp hs L x hx, ← heK]
  ring

/-- Fixed-genus critical expansion of the original boundary generating
function, with the precise Bessel product at leading order. -/
theorem boundary_complex_puiseux (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p) (L : Fin p → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z - (xCritical : ℂ)‖ < η →
      criticalRootParameter z ^ (complexity g p + dimension g p) * boundaryG P g p L z =
        boundaryCriticalAmplitude d P g p L (criticalRootParameter z) :=
  analytic_lens_identity _ _ _ (boundaryG_analyticAt P g p L)
    (boundaryCriticalAmplitude_analytic d P g p L) (boundary_real_puiseux d P g p hp hs L)

end WP.FixedGenus
