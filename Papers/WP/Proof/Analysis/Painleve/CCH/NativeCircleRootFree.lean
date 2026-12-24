import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleGeometry

/-! The actual open convex parameter domain and a genuinely root-free
explicit contour. The lower bound away from u=0 and the left-half-plane
bound near u=0 are proved on the whole circle, not postulated. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter Metric PainleveNativeElliptic
open scoped Topology

def circleParameterDomain : Set ℂ := {s | s.re < 0 ∧ ‖s‖ < 1 / 6}

def circleReference : ℂ := -1 / 12

lemma circleParameterDomain_eq : circleParameterDomain =
    {s : ℂ | s.re < 0} ∩ ball 0 (1 / 6) := by
  ext s
  simp only [circleParameterDomain, mem_ofPred_eq, mem_inter_iff, mem_ball, dist_zero_right]

lemma circleParameterDomain_open : IsOpen circleParameterDomain := by
  rw [circleParameterDomain_eq]
  exact (isOpen_lt Complex.continuous_re continuous_const).inter isOpen_ball

lemma circleParameterDomain_convex : Convex ℝ circleParameterDomain := by
  rw [circleParameterDomain_eq]
  exact (convex_halfSpace_re_lt 0).inter (convex_ball 0 (1 / 6))

lemma circleReference_mem : circleReference ∈ circleParameterDomain := by
  norm_num [circleReference, circleParameterDomain, norm_div, norm_neg]

lemma circleParameter_elliptic {s : ℂ} (hs : s ∈ circleParameterDomain) :
    (nativeWeierstrass s).IsElliptic := by
  apply (nativeWeierstrass_elliptic_iff s).mpr
  constructor
  · intro h
    have hh := hs.1
    rw [h] at hh
    norm_num at hh
  · intro h
    have hh := hs.2
    rw [h] at hh
    norm_num [norm_div, norm_neg] at hh

lemma circle_cubic_real_identity {u : ℂ} (hu : ‖u + 2‖ = 2) :
    (nativeCubic u 0).re = u.re * ((4 / 3 : ℝ) * u.re ^ 2 + 6 * u.re + 4) := by
  have hh := circle_norm_relation hu
  rw [Complex.sq_norm, Complex.normSq_apply] at hh
  have hc : u.re ^ 2 + u.im ^ 2 + 4 * u.re = 0 := by nlinarith
  norm_num [nativeCubic, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re]
  linear_combination -(u.re + 1) * hc

lemma circle_cubic_re_nonpos {u : ℂ} (hu : ‖u + 2‖ = 2) (hsmall : ‖u‖ ≤ 1) :
    (nativeCubic u 0).re ≤ 0 := by
  have hh := circle_norm_relation hu
  have ha : -(1 / 4 : ℝ) ≤ u.re ∧ u.re ≤ 0 := by
    constructor <;> nlinarith [sq_nonneg ‖u‖, norm_nonneg u]
  rw [circle_cubic_real_identity hu]
  apply mul_nonpos_of_nonpos_of_nonneg ha.2
  nlinarith [sq_nonneg u.re]

lemma circle_cubic_norm_lower {u : ℂ} (hu : ‖u + 2‖ = 2) (hlarge : 1 ≤ ‖u‖) :
    1 / 3 ≤ ‖nativeCubic u 0‖ := by
  have ht := norm_sub_le (u + 3) (1 : ℂ)
  rw [show u + 3 - 1 = u + 2 by ring, hu] at ht
  have hshift : 1 ≤ ‖u + 3‖ := by norm_num at ht; linarith
  have hp : nativeCubic u 0 = u ^ 2 * (u + 3) / 3 := by unfold nativeCubic; ring
  rw [hp, norm_div, norm_mul, norm_pow]
  norm_num only [Complex.norm_ofNat]
  have hs : 1 ≤ ‖u‖ ^ 2 := by nlinarith
  have hm := mul_le_mul hs hshift (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg ‖u‖)
  linarith

/-- The original cubic has no zero anywhere on this actual circle, for
all parameters in the full specified domain. -/
theorem circle_cubic_ne_zero {s u : ℂ} (hs : s ∈ circleParameterDomain)
    (hu : ‖u + 2‖ = 2) : nativeCubic u s ≠ 0 := by
  intro hz
  have he : nativeCubic u s = nativeCubic u 0 + s := by unfold nativeCubic; ring
  by_cases hsmall : ‖u‖ ≤ 1
  · have hre := congrArg Complex.re hz
    rw [he, Complex.add_re] at hre
    have hn := circle_cubic_re_nonpos hu hsmall
    have hsneg := hs.1
    norm_num at hre
    linarith
  · have hn := circle_cubic_norm_lower hu (le_of_not_ge hsmall)
    have heq : nativeCubic u 0 = -s := by linear_combination hz - he
    rw [heq, norm_neg] at hn
    linarith [hs.2]

lemma circle_cubic_parameter_ne_zero {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    nativeCubic (circleCoordinate (t : ℂ)) s ≠ 0 :=
  circle_cubic_ne_zero hs (circleCoordinate_real_circle t)

end WP.Analysis.PainleveNativeCircle
