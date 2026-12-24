import Papers.WP.Proof.Volumes.FixedGenusNumerator
import Papers.WP.Proof.Volumes.CriticalPuiseux

/-! A genuine positive leading Puiseux germ for every stable marked derivative.
In particular the third derivative treats all genera, including zero and one,
with pole order `5*g+1` in the square-root coordinate. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.FixedGenus
open WP.Analysis

def criticalAmplitude (d : CriticalFoldData) (P : PsiTheory) (g p : ℕ) (t : ℂ) : ℂ :=
  numerator P g p ((y₀:ℂ)-d.D t) *
    ((d.c:ℂ)⁻¹*d.Ξ t)^(complexity g p+dimension g p)

lemma criticalAmplitude_analytic (d : CriticalFoldData) (P : PsiTheory) (g p : ℕ) :
    AnalyticAt ℂ (criticalAmplitude d P g p) 0 :=
  ((numerator_analytic P g p _).comp (analyticAt_const.sub d.D_analytic)).mul
    ((analyticAt_const.mul d.Xi_analytic).pow _)

lemma criticalAmplitude_zero (d : CriticalFoldData) (P : PsiTheory) (g p : ℕ) :
    criticalAmplitude d P g p 0 =
      ((criticalCoefficient P g p/d.c^(complexity g p+dimension g p):ℝ):ℂ) := by
  simp only [criticalAmplitude,d.D_zero,sub_zero,d.Xi_zero,mul_one,numerator_critical_eq]
  push_cast
  simp only [div_eq_mul_inv,inv_pow]

lemma criticalAmplitude_zero_pos (d : CriticalFoldData) (P : PsiTheory) (g p : ℕ)
    (hs : Stable g p) : 0 < (criticalAmplitude d P g p 0).re := by
  rw [criticalAmplitude_zero,Complex.ofReal_re]
  exact div_pos (criticalCoefficient_pos P g p hs) (pow_pos d.c_pos _)

lemma marked_real_puiseux (d : CriticalFoldData) (P : PsiTheory) (g p : ℕ)
    (hs : Stable g p) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (((Real.sqrt ε:ℝ):ℂ))^(complexity g p+dimension g p) *
        iteratedDeriv p (Phi P g) ((xCritical*(1-ε):ℝ):ℂ) =
      criticalAmplitude d P g p (((Real.sqrt ε:ℝ):ℂ)) := by
  have ht : Tendsto (fun ε : ℝ => ((Real.sqrt ε:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ => ((Real.sqrt ε:ℝ):ℂ)) 0 := by fun_prop
    simpa only [Real.sqrt_zero,Complex.ofReal_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hlt,d.inverseY_coordinate,ht.eventually d.residue_identity]
    with ε hε hεlt hcoord hres
  have hpε : 0 < ε := hε
  let x : ℝ := xCritical*(1-ε)
  let t : ℂ := ((Real.sqrt ε:ℝ):ℂ)
  have hx : x ∈ Ico (0:ℝ) xCritical := by
    dsimp [x]
    constructor
    · exact (mul_pos critical_x_pos (sub_pos.mpr hεlt)).le
    · nlinarith [critical_x_pos]
  have htn : t ≠ 0 := by dsimp [t];exact_mod_cast (Real.sqrt_pos.mpr hpε).ne'
  have hDY : (y₀:ℂ)-d.D t = (inverseY x:ℂ) := by
    dsimp [t]
    rw [hcoord]
    push_cast
    ring
  have hr := hres htn
  rw [hDY] at hr
  have he : deriv X (inverseY x:ℂ)*((d.c:ℂ)⁻¹*d.Ξ t) = t := by
    have hdiv : (deriv X (inverseY x:ℂ)*((d.c:ℂ)⁻¹*d.Ξ t))/t = 1 := by
      simpa only [mul_div_assoc] using hr
    simpa only [one_mul] using (div_eq_iff htn).mp hdiv
  have heK := congrArg (fun w : ℂ => w^(complexity g p+dimension g p)) he
  rw [mul_pow] at heK
  change t^(complexity g p+dimension g p)*iteratedDeriv p (Phi P g) (x:ℂ) = _
  dsimp only [criticalAmplitude]
  rw [hDY,numerator_Phi_real P g p hs x hx]
  calc
    _ = iteratedDeriv p (Phi P g) (x:ℂ) *
        ((deriv X (inverseY x:ℂ))^(complexity g p+dimension g p) *
          ((d.c:ℂ)⁻¹*d.Ξ t)^(complexity g p+dimension g p)) := by rw [heK,mul_comm]
    _ = _ := by ring

lemma marked_scaled_critical_tendsto (d : CriticalFoldData) (P : PsiTheory) (g p : ℕ)
    (hs : Stable g p) :
    Tendsto (fun ε : ℝ => ((Real.sqrt ε:ℝ):ℂ)^(complexity g p+dimension g p) *
      iteratedDeriv p (Phi P g) ((xCritical*(1-ε):ℝ):ℂ))
      (𝓝[>] 0) (𝓝 ((criticalCoefficient P g p/d.c^(complexity g p+dimension g p):ℝ):ℂ)) := by
  have ht : Tendsto (fun ε : ℝ => ((Real.sqrt ε:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ => ((Real.sqrt ε:ℝ):ℂ)) 0 := by fun_prop
    simpa only [Real.sqrt_zero,Complex.ofReal_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h := (criticalAmplitude_analytic d P g p).continuousAt.tendsto.comp ht
  rw [criticalAmplitude_zero] at h
  apply h.congr'
  filter_upwards [marked_real_puiseux d P g p hs] with ε hε
  exact hε.symm

/-- Continue a real square-root germ over the actual complex lens. -/
lemma analytic_lens_identity (f A : ℂ → ℂ) (k : ℕ)
    (hf : ∀ z : ℂ, ‖z‖ < xCritical → AnalyticAt ℂ f z)
    (hA : AnalyticAt ℂ A 0)
    (he : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((Real.sqrt ε:ℝ):ℂ)^k * f ((xCritical*(1-ε):ℝ):ℂ) = A ((Real.sqrt ε:ℝ):ℂ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z-(xCritical:ℂ)‖ < η →
      (criticalRootParameter z)^k * f z = A (criticalRootParameter z) := by
  have hxc := critical_x_pos
  have hrealEv : ∀ᶠ ε : ℝ in 𝓝 0, 0 < ε →
      ((Real.sqrt ε:ℝ):ℂ)^k * f ((xCritical*(1-ε):ℝ):ℂ) = A ((Real.sqrt ε:ℝ):ℂ) :=
    eventually_nhdsWithin_iff.mp he
  obtain ⟨ε₁,hε₁,hreal⟩ := Metric.eventually_nhds_iff.mp hrealEv
  obtain ⟨r,hr,hAa⟩ := Metric.eventually_nhds_iff.mp hA.eventually_analyticAt
  let η : ℝ := min (xCritical/2) (min (xCritical*ε₁/2) (xCritical*r^2/4))
  have hη : 0 < η := lt_min (half_pos critical_x_pos)
    (lt_min (by positivity) (by positivity))
  have hηx : η ≤ xCritical/2 := min_le_left _ _
  have hηε : η ≤ xCritical*ε₁/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηr : η ≤ xCritical*r^2 := by
    have ht := (min_le_right (xCritical/2) (min (xCritical*ε₁/2) (xCritical*r^2/4))).trans (min_le_right _ _)
    change η ≤ xCritical*r^2/4 at ht
    have hp : 0 < xCritical*r^2 := by positivity
    linarith
  let Ω : Set ℂ := Metric.ball (xCritical:ℂ) η ∩ Metric.ball (0:ℂ) xCritical
  let F : ℂ → ℂ := fun z => (criticalRootParameter z)^k * f z
  let G : ℂ → ℂ := fun z => A (criticalRootParameter z)
  have hnorm (z : ℂ) (hz : z ∈ Ω) : ‖z‖ < xCritical := by
    simpa only [Metric.mem_ball,dist_zero_right] using hz.2
  have hnear (z : ℂ) (hz : z ∈ Ω) : ‖z-(xCritical:ℂ)‖ < η := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hz.1
  have hF : AnalyticOnNhd ℂ F Ω := by
    intro z hz
    exact ((criticalRootParameter_analytic z (hnorm z hz)).pow k).mul (hf z (hnorm z hz))
  have hG : AnalyticOnNhd ℂ G Ω := by
    intro z hz
    have hsmall := criticalRootParameter_small z r hr ((hnear z hz).trans_le hηr)
    exact (hAa (by simpa only [dist_zero_right] using hsmall)).comp
      (criticalRootParameter_analytic z (hnorm z hz))
  have hrealFG (x : ℝ) (hx : x ∈ Ioo (xCritical-η) xCritical) : F (x:ℂ)=G (x:ℂ) := by
    let ε : ℝ := 1-x/xCritical
    have hε : 0 < ε := by have ht := (div_lt_one critical_x_pos).mpr hx.2;dsimp [ε];linarith
    have hsmall : ε < ε₁ := by
      have ht : xCritical-x < η := by linarith [hx.1]
      have heq : ε=(xCritical-x)/xCritical := by dsimp [ε];field_simp [hxc.ne']
      rw [heq]
      apply (div_lt_iff₀ hxc).2
      nlinarith
    have hh := hreal (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hε] using hsmall) hε
    have hxε : xCritical*(1-ε)=x := by dsimp [ε];field_simp [critical_x_pos.ne']; ring
    rw [hxε] at hh
    dsimp [F,G]
    rw [criticalRootParameter_real x hx.2]
    exact hh
  let x₀ : ℝ := xCritical-η/2
  have hx₀ : x₀ ∈ Ioo (xCritical-η) xCritical := by dsimp [x₀];constructor <;> linarith
  have hx₀p : 0 < x₀ := by dsimp [x₀];linarith
  have hmem : (x₀:ℂ) ∈ Ω := by
    constructor
    · rw [Metric.mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_neg (by dsimp [x₀];linarith : x₀-xCritical < 0)]
      dsimp [x₀]
      linarith
    · rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx₀p]
      exact hx₀.2
  have hid : EqOn F G Ω := by
    apply complex_identity_of_real_germ _ _ Ω x₀ hF hG
      (((convex_ball (xCritical:ℂ) η).inter (convex_ball (0:ℂ) xCritical)).isPreconnected) hmem
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
    exact hrealFG x hx
  refine ⟨η,hη,?_⟩
  intro z hz hnearz
  exact hid ⟨by simpa only [Metric.mem_ball,dist_eq_norm] using hnearz,
    by simpa only [Metric.mem_ball,dist_zero_right] using hz⟩

lemma marked_complex_puiseux (d : CriticalFoldData) (P : PsiTheory) (g p : ℕ)
    (hs : Stable g p) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z-(xCritical:ℂ)‖ < η →
      (criticalRootParameter z)^(complexity g p+dimension g p) * iteratedDeriv p (Phi P g) z =
        criticalAmplitude d P g p (criticalRootParameter z) :=
  analytic_lens_identity _ _ _
    (fun z hz => by simpa only [iteratedDeriv_eq_iterate] using
      (Phi_analyticAt_open_disk P g z hz).iterated_deriv p)
    (criticalAmplitude_analytic d P g p) (marked_real_puiseux d P g p hs)

/-- All genera have a positive Laurent principal term after three derivatives.
The germ is proved for the original `Phi`, on a genuine complex neighborhood
inside the cusp disk. No coefficient transfer is asserted here. -/
theorem third_derivative_positive_puiseux (P : PsiTheory) (g : ℕ) :
    ∃ (A : ℂ → ℂ) (K η : ℝ), 0 < K ∧ 0 < η ∧ AnalyticAt ℂ A 0 ∧ A 0=(K:ℂ) ∧
      ∀ z : ℂ, ‖z‖ < xCritical → ‖z-(xCritical:ℂ)‖ < η →
        iteratedDeriv 3 (Phi P g) z = A (criticalRootParameter z)/(criticalRootParameter z)^(5*g+1) := by
  obtain ⟨d⟩ := exists_criticalFoldData
  have hs : Stable g 3 := by unfold Stable;omega
  obtain ⟨η,hη,hid⟩ := marked_complex_puiseux d P g 3 hs
  refine ⟨criticalAmplitude d P g 3,criticalCoefficient P g 3/d.c^(complexity g 3+dimension g 3),
    η,div_pos (third_criticalCoefficient_pos P g) (pow_pos d.c_pos _),hη,
    criticalAmplitude_analytic d P g 3,criticalAmplitude_zero d P g 3,?_⟩
  intro z hz hn
  have h := hid z hz hn
  rw [third_pole_order] at h
  apply (eq_div_iff (pow_ne_zero _ (criticalRootParameter_ne_zero z hz))).mpr
  simpa only [mul_comm] using h

end WP.FixedGenus
