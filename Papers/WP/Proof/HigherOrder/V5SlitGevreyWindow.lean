import Math.Analysis.SlitDiskComparison

/-! A fixed standardized spatial radius supplies a sqrt(h) Fourier window.
The slit transfer absorbs its true quadratic complex growth into the actual
linear-exponential real error. Constants precede the scale h. -/
noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology
lemma slit_gevrey_one_window_constants (R D E C a : ℝ)
    (hR : 0 < R) (hD : 0 < D) (hE : 0 < E) (hC : 0 < C) (ha : 0 < a) :
    ∃ τ b C0 H : ℝ, 0 < τ ∧ 0 < b ∧ 0 < C0 ∧ 0 < H ∧
      ∀ h : ℝ, H ≤ h → 0 < h ∧
        2*C*Real.exp (-a*h) ≤ 1/2 ∧
        16*(τ*Real.sqrt h) < R*Real.sqrt h ∧
        4*Real.sqrt (2*C*Real.exp (-a*h)) *
          (D*Real.exp (E*(16*(τ*Real.sqrt h))^2)) ≤ C0*Real.exp (-b*h) := by
  let τ : ℝ := min (R/32) (min 1 (Real.sqrt (a/(2048*E))))
  have hτ : 0 < τ := lt_min (by positivity)
    (lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity)))
  have hτsqrt : τ ≤ Real.sqrt (a/(2048*E)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hτ2 : τ^2 ≤ a/(2048*E) :=
    (pow_le_pow_left₀ hτ.le hτsqrt 2).trans_eq (Real.sq_sqrt (by positivity))
  have hbudget : 256*E*τ^2 ≤ a/8 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2048*E)).mp hτ2
    nlinarith
  have hτR : 16*τ < R := by
    have ht : τ ≤ R/32 := min_le_left _ _
    nlinarith
  have hlin : Tendsto (fun h : ℝ => a*h) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have heps : Tendsto (fun h : ℝ => 2*C*Real.exp (-a*h)) atTop (𝓝 (0 : ℝ)) := by
    have ht := ((Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp hlin))).const_mul (2*C)
    simpa only [Function.comp_def,neg_mul,mul_zero] using ht
  obtain ⟨He,hHe⟩ := eventually_atTop.1
    (heps.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)))
  let H : ℝ := max 1 He
  let C0 : ℝ := 4*Real.sqrt (2*C)*D
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨τ,a/4,C0,H,hτ,by positivity,hC0,hH,?_⟩
  intro h hh
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hhp : 0 < h := zero_lt_one.trans_le hh1
  have he : 2*C*Real.exp (-a*h) < 1/2 := hHe h ((le_max_right _ _).trans hh)
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hhp
  have h16 : 16*(τ*Real.sqrt h) < R*Real.sqrt h := by
    convert mul_lt_mul_of_pos_right hτR hs using 1
    ring
  refine ⟨hhp,he.le,h16,?_⟩
  have hsqrt : Real.sqrt (2*C*Real.exp (-a*h)) =
      Real.sqrt (2*C)*Real.exp (-a*h/2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*C)]
    have ht : (Real.exp (-a*h/2))^2 = Real.exp (-a*h) := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    rw [ht]
  have hscale : E*(16*(τ*Real.sqrt h))^2 = 256*E*τ^2*h := by
    calc
      _ = 256*E*τ^2*(Real.sqrt h)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hhp.le]
  rw [hsqrt]
  calc
    _ = C0*Real.exp (-a*h/2+E*(16*(τ*Real.sqrt h))^2) := by
      rw [Real.exp_add]
      dsimp [C0]
      ring
    _ ≤ C0*Real.exp (-(a/4)*h) := by
      apply mul_le_mul_of_nonneg_left _ hC0.le
      apply Real.exp_le_exp.mpr
      rw [hscale]
      nlinarith [mul_le_mul_of_nonneg_right hbudget hhp.le]

/-- A fixed spatial cap stays inside the true standardized Fourier period. -/
lemma linear_fourier_window (h v τ b : ℝ) (hh : 1 ≤ h) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (_hb : 0 < b) (hbv : b ≤ Real.sqrt v) (hτb : τ ≤ Real.pi*b) :
    (τ*Real.sqrt h)^2 ≤ h ∧ τ*Real.sqrt h ≤ Real.pi*Real.sqrt (h*v) := by
  have hh0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1).trans hh
  constructor
  · rw [mul_pow,Real.sq_sqrt hh0]
    exact mul_le_of_le_one_left hh0 (pow_le_one₀ hτ hτ1)
  · rw [Real.sqrt_mul hh0]
    calc
      _ ≤ (Real.pi*b)*Real.sqrt h :=
        mul_le_mul_of_nonneg_right hτb (Real.sqrt_nonneg h)
      _ ≤ (Real.pi*Real.sqrt v)*Real.sqrt h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbv Real.pi_pos.le)
          (Real.sqrt_nonneg h)
      _ = _ := by ring
end WP.Analysis.V5
