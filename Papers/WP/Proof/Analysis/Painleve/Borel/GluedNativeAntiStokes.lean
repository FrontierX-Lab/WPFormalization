import Papers.WP.Proof.Analysis.Painleve.Borel.GluedNativeExterior

/-! The actual constructed canonical Laplace solution has zero anti-Stokes
parameter. This does not classify arbitrary original `NativeSmall` functions. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter
open scoped Topology
open WP.External.PainleveAnalytic

lemma nativeAntiStokesRay_re (s : Side) (t : ℝ) : (ray (sideSign s*Real.pi/2) t).re=0 := by
  cases s <;> simp [sideSign, ray, Complex.mul_re, Complex.mul_im, Complex.exp_re, neg_div]

lemma nativeAntiStokesRay_norm (s : Side) (t : ℝ) (ht : 0≤t) :
    ‖ray (sideSign s*Real.pi/2) t‖=t := by
  rw [ray, norm_mul, Complex.norm_of_nonneg ht, complexPhase_norm, mul_one]

lemma nativeAntiStokesRay_phase_re (s : Side) (t : ℝ) :
    (ray (sideSign s*Real.pi/2) t*
      Complex.exp (Complex.I*((-sideSign s*(Real.pi/2):ℝ):ℂ))).re=t := by
  rw [ray_complexPhase_product_re]
  rw [show sideSign s*Real.pi/2+-sideSign s*(Real.pi/2)=0 by ring, Real.cos_zero, mul_one]

lemma complexSqrt_sq (z : ℂ) : Complex.sqrt z^2=z :=
  Complex.cpow_nat_inv_pow z (by norm_num : (2:ℕ)≠0)

lemma nativeAntiStokesRay_sqrt_norm_le (s : Side) (t : ℝ) (ht : 1≤t) :
    ‖Complex.sqrt (ray (sideSign s*Real.pi/2) t)‖≤t := by
  have hn : ‖Complex.sqrt (ray (sideSign s*Real.pi/2) t)‖^2=t := by
    rw [← norm_pow, complexSqrt_sq, nativeAntiStokesRay_norm s t (by linarith)]
  nlinarith [norm_nonneg (Complex.sqrt (ray (sideSign s*Real.pi/2) t))]

lemma gluedNativeLaplace_antiStokes_decay (s : Side) :
    ∃ C R : ℝ, 0<C ∧ 0<R ∧ ∀ t : ℝ, R≤t →
      ‖Complex.sqrt (ray (sideSign s*Real.pi/2) t)*Complex.exp (ray (sideSign s*Real.pi/2) t)*
        gluedNativeLaplace (-sideSign s) (ray (sideSign s*Real.pi/2) t)‖≤C*Real.rpow t (-3) := by
  let u : SignedLaplaceRay (-sideSign s) := ⟨Complex.exp (Complex.I*((-sideSign s*(Real.pi/2):ℝ):ℂ)),
    complexPhase_norm _, signed_small_phase_positive (nativeBorelSide_abs s)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])⟩
  obtain ⟨C,R,hC,hR,hb⟩ := nativeLaplace_uniform_cone_decay u.property.1
    (signedLaplaceRay_im_ne_zero u) (by norm_num : (0:ℝ)<1)
  refine ⟨C,max R 1,hC,lt_max_of_lt_right zero_lt_one,?_⟩
  intro t ht
  have ht1 : 1≤t := (le_max_right _ _).trans ht
  have ht0 : 0<t := lt_of_lt_of_le zero_lt_one ht1
  have he : (1:ℝ)*t≤(ray (sideSign s*Real.pi/2) t*u.val).re := by
    simpa only [one_mul, u, nativeAntiStokesRay_phase_re] using (le_refl t)
  obtain ⟨hd,hb'⟩ := hb t ((le_max_left _ _).trans ht) (ray (sideSign s*Real.pi/2) t) he
  have hG : ‖gluedNativeLaplace (-sideSign s) (ray (sideSign s*Real.pi/2) t)‖≤C*Real.rpow t (-4) := by
    rw [gluedNativeLaplace_eq_on_ray (nativeBorelSide_abs s) u hd]
    exact hb'
  rw [norm_mul, norm_mul, Complex.norm_exp, nativeAntiStokesRay_re, Real.exp_zero, mul_one]
  calc
    _ ≤ t*(C*Real.rpow t (-4)) := mul_le_mul (nativeAntiStokesRay_sqrt_norm_le s t ht1)
      hG (norm_nonneg _) ht0.le
    _ = C*(Real.rpow t 1*Real.rpow t (-4)) := by
      have hp : Real.rpow t 1=t := Real.rpow_one t
      rw [hp]
      ring
    _ = C*Real.rpow t (-3) := by
      have hp : Real.rpow t (-3)=Real.rpow t 1*Real.rpow t (-4) := by
        convert Real.rpow_add ht0 (1:ℝ) (-4:ℝ) using 1
        norm_num
      rw [hp]

/-- The exact original anti-Stokes expression tends to zero for the actually
constructed canonical sum. No quantification over other solutions is inferred. -/
theorem gluedNativeLaplace_antiStokes_limit (s : Side) :
    Tendsto (fun t : ℝ => Complex.sqrt (ray (sideSign s*Real.pi/2) t)*
      Complex.exp (ray (sideSign s*Real.pi/2) t)*
      gluedNativeLaplace (-sideSign s) (ray (sideSign s*Real.pi/2) t)) atTop (𝓝 0) := by
  obtain ⟨C,R,_,_,hb⟩ := gluedNativeLaplace_antiStokes_decay s
  apply squeeze_zero_norm' (a := fun t : ℝ => C*Real.rpow t (-3))
  · filter_upwards [eventually_ge_atTop R] with t ht
    exact hb t ht
  · convert (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3)).const_mul C using 1
    norm_num

end WP.Analysis.PainleveBorel
