import Papers.WP.Proof.Local.ConformalWitness.NativeBrownianCriterion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.WP.Proof.Local.BrownianMoments
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Papers.WP.Proof.Local.BrownianPointProcess
import Papers.WP.Proof.Local.BrownianTaylor

/-! Pointwise second-order expansion in the actual real chart. The
remainder admits an arbitrarily small quadratic term with a quartic tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar


namespace BrownianEstimates

open Metric
open WP.V5.Geometry.ConformalNormal (euclideanLaplacian)

private theorem second_local {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hfd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℂ, ‖d‖ < r →
      ‖f (z + d) - f z - fderiv ℝ f z d - fderiv ℝ (fderiv ℝ f) z d d / 2‖ ≤
        ε * ‖d‖ ^ 2 := by
  let L := fderiv ℝ f z
  let H := fderiv ℝ (fderiv ℝ f) z
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ha : ∀ᶠ w in 𝓝 z, ‖fderiv ℝ f w - L - H (w - z)‖ ≤ ε * ‖w - z‖ :=
    hd.hasFDerivAt.isLittleO.bound he
  obtain ⟨r, hr, hk⟩ := Metric.eventually_nhds_iff.mp (hfd.and ha)
  refine ⟨r, hr, fun d h => ?_⟩
  let a := fun t : ℝ => z + t • d
  let g := fun t : ℝ => f (a t) - t * L d - t ^ 2 * (H d d / 2)
  let b := fun t : ℝ => fderiv ℝ f (a t) d - L d - t * H d d
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖a t - z‖ ≤ ‖d‖ := by
    simp only [a, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (a t) z < r :=
    (dist_eq_norm _ _).trans_lt ((hh t ht).trans_lt h)
  have hg (t : ℝ) (hti : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (b t) (Icc (0 : ℝ) 1) t := by
    have ha' : HasDerivAt a d t := by
      simpa only [a, one_smul] using (((hasDerivAt_id' t).smul_const d).const_add z)
    have hf' := (hk (ht t hti)).1.hasFDerivAt.comp_hasDerivAt t ha'
    apply HasDerivAt.hasDerivWithinAt
    convert (hf'.sub ((hasDerivAt_id' t).mul_const (L d))).sub
      (((hasDerivAt_id' t).pow 2).mul_const (H d d / 2)) using 1
    · funext u; rfl
    · unfold b
      ring
  have hb (t : ℝ) (hti : t ∈ Icc (0 : ℝ) 1) : ‖b t‖ ≤ ε * ‖d‖ ^ 2 := by
    have heq : b t = (fderiv ℝ f (a t) - L - H (a t - z)) d := by
      simp only [b, a, add_sub_cancel_left, map_smul, sub_apply,
        smul_apply, smul_eq_mul]
    rw [heq, pow_two, ← mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ d).trans (mul_le_mul_of_nonneg_right
      ((hk (ht t hti)).2.trans (mul_le_mul_of_nonneg_left (hh t hti) he.le)) (norm_nonneg _))
  have hp := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have heq : g 1 - g 0 = f (z + d) - f z - L d - H d d / 2 := by
    simp [g, a]
    ring
  rw [heq, sub_zero, norm_one, mul_one] at hp
  exact hp

theorem second_global {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hfd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w) {ε : ℝ} (he : 0 < ε)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ D : ℝ, ∀ d : ℂ, ‖f (z + d) - f z - fderiv ℝ f z d‖ ≤ B * ‖d‖ ^ 2 →
      ‖f (z + d) - f z - fderiv ℝ f z d -
      fderiv ℝ (fderiv ℝ f) z d d / 2‖ ≤ ε * ‖d‖ ^ 2 + D * (d.re ^ 4 + d.im ^ 4) := by
  obtain ⟨r, hr, hb⟩ := second_local hf hfd he
  let H := fderiv ℝ (fderiv ℝ f) z
  let C := B + ‖H‖ / 2
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C / r ^ 2 * 2, fun d ht => ?_⟩
  by_cases hd : ‖d‖ < r
  · exact (hb d hd).trans (le_add_of_nonneg_right (by positivity))
  have hh : ‖H d d / 2‖ ≤ ‖H‖ / 2 * ‖d‖ ^ 2 := by
    rw [norm_div, Real.norm_ofNat]
    have hh' := (H d).le_opNorm d
    have hh'' := mul_le_mul_of_nonneg_right (H.le_opNorm d) (norm_nonneg d)
    linarith
  apply (norm_sub_le _ _).trans
  apply (add_le_add ht hh).trans
  rw [← add_mul]
  refine (show C * ‖d‖ ^ 2 ≤ C / r ^ 2 * 2 * (d.re ^ 4 + d.im ^ 4) from ?_).trans
    (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ C / r ^ 2 * (‖d‖ ^ 2 * ‖d‖ ^ 2) := by
      have hδ : r ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ hr.le (le_of_not_gt hd) 2
      calc
        _ = C / r ^ 2 * (r ^ 2 * ‖d‖ ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hδ (sq_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc (C / r ^ 2) 2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg (d.re ^ 2 - d.im ^ 2)]

theorem right_derivative_of_moment_bounds
    {P J M : ℝ → ℝ} {j a : ℝ} (hJ0 : J 0 = 0) (hM0 : M 0 = 0)
    (hJ : HasDerivWithinAt J j (Ici 0) 0) (hM : HasDerivWithinAt M 0 (Ici 0) 0)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ h : ℝ, 0 < h →
      ‖P h - P 0 - a * J h‖ ≤ ε * J h + D * M h) :
    HasDerivWithinAt P (a * j) (Ici 0) 0 := by
  have h0 : (0 : ℝ) ∉ Ioi 0 := by simp
  have hj := (hasDerivWithinAt_iff_tendsto_slope' h0).mp (hJ.mono Ioi_subset_Ici_self)
  have hm := (hasDerivWithinAt_iff_tendsto_slope' h0).mp (hM.mono Ioi_subset_Ici_self)
  apply hasDerivWithinAt_Ioi_iff_Ici.mp
  apply (hasDerivWithinAt_iff_tendsto_slope' h0).mpr
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  let ε := δ / (|j| + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨D, hd⟩ := hb ε he
  have hlim := ((hj.const_mul ε).add (hm.const_mul D)).add
    ((hj.const_mul a).sub_const (a * j)).norm
  have hδ' : ε * j + D * 0 + ‖a * j - a * j‖ < δ := by
    simp only [mul_zero, add_zero, sub_self, norm_zero]
    have ht := mul_lt_mul_of_pos_left
      ((le_abs_self j).trans_lt (lt_add_one _)) he
    exact ht.trans_eq (div_mul_cancel₀ δ (by positivity : |j| + 1 ≠ 0))
  filter_upwards [hlim.eventually (gt_mem_nhds hδ'), self_mem_nhdsWithin] with h hh hp
  change 0 < h at hp
  have hdiff : ‖slope P 0 h - a * slope J 0 h‖ ≤ ε * slope J 0 h + D * slope M 0 h := by
    simp only [slope_def_field, hJ0, hM0, sub_zero, ← mul_div_assoc,
      ← sub_div, ← add_div, norm_div, Real.norm_eq_abs h, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hd h hp) hp.le
  refine (dist_triangle (slope P 0 h) (a * slope J 0 h) (a * j)).trans_lt ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (add_le_add_left hdiff _).trans_lt hh

end BrownianEstimates
end WP.V5.Local.ConformalWitness.AnchoredHull

end

/-! Algebra of the two displacement coordinates and their expectations.
The trace below is computed using the original two directional derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar


namespace BrownianEstimates

open WP.V5.Geometry.ConformalNormal (euclideanLaplacian)

variable {X : Type*} {pointFrom : ℍ → X → ℝ≥0 → ℍ}

def displacement (pointFrom : ℍ → X → ℝ≥0 → ℍ) (z : ℍ) (h : ℝ≥0) (p : X) : ℂ :=
  (pointFrom z p h : ℂ) - z

theorem displacement_norm (z : ℍ) (h : ℝ≥0) (p : X) :
    ‖displacement pointFrom z h p‖ ^ 2 =
      dx pointFrom z h p ^ 2 + dy pointFrom z h p ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  rfl

private theorem displacement_eq (z : ℍ) (h : ℝ≥0) (p : X) :
    displacement pointFrom z h p =
      dx pointFrom z h p • (1 : ℂ) + dy pointFrom z h p • Complex.I := by
  simp only [Complex.real_smul, mul_one]
  exact (Complex.re_add_im (displacement pointFrom z h p)).symm

theorem laplacian_trace {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    euclideanLaplacian f z = fderiv ℝ (fderiv ℝ f) z 1 1 +
      fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold euclideanLaplacian
  rw [fderiv_clm_apply hd (differentiableAt_const (1 : ℂ)),
    fderiv_clm_apply hd (differentiableAt_const Complex.I)]
  simp

namespace PointMoments

variable [MeasurableSpace X] {μ : Measure X} (M : PointMoments μ pointFrom)

include M

theorem integrable_xy (z : ℍ) (h : ℝ≥0) :
    Integrable (fun p => dx pointFrom z h p * dy pointFrom z h p) μ := by
  refine Integrable.mono' ((M.integrable_x2 z h).add (M.integrable_y2 z h))
    ((M.integrable_x z h).aestronglyMeasurable.mul (M.integrable_y z h).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun p => ?_
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|dx pointFrom z h p| - |dy pointFrom z h p|),
    sq_abs (dx pointFrom z h p), sq_abs (dy pointFrom z h p),
    sq_nonneg (dx pointFrom z h p), sq_nonneg (dy pointFrom z h p)]

theorem linear_moment (z : ℍ) (h : ℝ≥0) (L : ℂ →L[ℝ] ℝ) :
    Integrable (fun p => L (displacement pointFrom z h p)) μ ∧
    (∫ p, L (displacement pointFrom z h p) ∂μ) = 0 := by
  have he (p : X) : L (displacement pointFrom z h p) =
      L 1 * dx pointFrom z h p + L Complex.I * dy pointFrom z h p := by
    rw [displacement_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hi := (M.integrable_x z h).const_mul (L 1)
  have hj := (M.integrable_y z h).const_mul (L Complex.I)
  simp_rw [he]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, integral_const_mul, integral_const_mul,
    M.mean_x, M.mean_y, mul_zero, mul_zero, add_zero]

theorem quadratic_moment (z : ℍ) (h : ℝ≥0) (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    let d := displacement pointFrom z h
    Integrable (fun p => H (d p) (d p) / 2) μ ∧
      (∫ p, H (d p) (d p) / 2 ∂μ) =
        (H 1 1 + H Complex.I Complex.I) / 2 * (z.im ^ 2 * (Real.exp (h : ℝ) - 1)) := by
  let d := displacement pointFrom z h
  let c := H 1 Complex.I + H Complex.I 1
  have he (p : X) : H (d p) (d p) =
      H 1 1 * dx pointFrom z h p ^ 2 + H Complex.I Complex.I * dy pointFrom z h p ^ 2 +
      c * (dx pointFrom z h p * dy pointFrom z h p) := by
    simp only [d, displacement_eq, c, map_add, map_smul, smul_apply, add_apply, smul_eq_mul]
    ring
  have hi := (M.integrable_x2 z h).const_mul (H 1 1)
  have hj := (M.integrable_y2 z h).const_mul (H Complex.I Complex.I)
  have hk := (M.integrable_xy z h).const_mul c
  have hij : Integrable (fun p => H 1 1 * dx pointFrom z h p ^ 2 +
      H Complex.I Complex.I * dy pointFrom z h p ^ 2) μ := hi.add hj
  dsimp only
  simp_rw [show displacement pointFrom z h = d from rfl, he]
  refine ⟨((hi.add hj).add hk).div_const _, ?_⟩
  rw [integral_div, integral_add hij hk, integral_add hi hj, integral_const_mul,
    integral_const_mul, integral_const_mul, M.second_x, M.second_y, M.mean_xy]
  ring

theorem square_moment (z : ℍ) (h : ℝ≥0) :
    Integrable (fun p => ‖displacement pointFrom z h p‖ ^ 2) μ ∧
      (∫ p, ‖displacement pointFrom z h p‖ ^ 2 ∂μ) =
        2 * (z.im ^ 2 * (Real.exp (h : ℝ) - 1)) := by
  simp_rw [displacement_norm]
  refine ⟨(M.integrable_x2 z h).add (M.integrable_y2 z h), ?_⟩
  rw [integral_add (M.integrable_x2 z h) (M.integrable_y2 z h), M.second_x, M.second_y, two_mul]

end PointMoments
end BrownianEstimates
end WP.V5.Local.ConformalWitness.AnchoredHull

end

/-! The first two coordinate moments determine the generator. The
fourth moments control the contribution outside a Taylor neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar


namespace BrownianEstimates.PointMoments

open WP.V5.Geometry.ConformalNormal (euclideanLaplacian)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {pointFrom : ℍ → X → ℝ≥0 → ℍ} (M : PointMoments μ pointFrom)

include M

theorem transition_error (z : ℍ) {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f (z : ℂ))
    (hfd : ∀ᶠ w in 𝓝 (z : ℂ), DifferentiableAt ℝ f w)
    (hi : ∀ t, Integrable (fun p => f (pointFrom z p t)) μ)
    {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ w : ℍ, ‖f w - f z - fderiv ℝ f (z : ℂ) ((w : ℂ) - z)‖ ≤
      B * ‖(w : ℂ) - z‖ ^ 2) (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℝ, ∀ t : ℝ≥0,
      ‖(∫ p, f (pointFrom z p t) ∂μ) - f z -
        euclideanLaplacian f z / 2 * (z.im ^ 2 * (Real.exp (t : ℝ) - 1))‖ ≤
      ε * (z.im ^ 2 * (Real.exp (t : ℝ) - 1)) +
        D * ((∫ p, dx pointFrom z t p ^ 4 ∂μ) + ∫ p, dy pointFrom z t p ^ 4 ∂μ) := by
  obtain ⟨D, hd⟩ := second_global hf hfd (half_pos he) hB
  refine ⟨D, fun t => ?_⟩
  let d := displacement pointFrom z t
  let L := fderiv ℝ f (z : ℂ)
  let H := fderiv ℝ (fderiv ℝ f) (z : ℂ)
  let R := fun p => f (pointFrom z p t) - f z - L (d p) - H (d p) (d p) / 2
  let Q4 := fun p => dx pointFrom z t p ^ 4 + dy pointFrom z t p ^ 4
  have hr (p : X) : ‖R p‖ ≤ ε / 2 * ‖d p‖ ^ 2 + D * Q4 p := by
    have hdp : (z : ℂ) + d p = pointFrom z p t := add_sub_cancel _ _
    have hx : ‖f ((z : ℂ) + d p) - f z - L (d p)‖ ≤ B * ‖d p‖ ^ 2 := by
      rw [hdp]
      exact ht _
    have hy := hd (d p) hx
    rw [hdp] at hy
    exact hy
  have i4 : Integrable Q4 μ := (M.integrable_x4 z t).add (M.integrable_y4 z t)
  obtain ⟨il, el⟩ := M.linear_moment z t L
  obtain ⟨iq, eq⟩ := M.quadratic_moment z t H
  obtain ⟨isq, esq⟩ := M.square_moment z t
  have ih := isq.const_mul (ε / 2)
  have ik := i4.const_mul D
  have hn : ‖∫ p, R p ∂μ‖ ≤ ∫ p, ε / 2 * ‖d p‖ ^ 2 + D * Q4 p ∂μ :=
    norm_integral_le_of_norm_le (ih.add ik) (Eventually.of_forall hr)
  have er : (∫ p, R p ∂μ) = (∫ p, f (pointFrom z p t) ∂μ) - f z -
      euclideanLaplacian f z / 2 * (z.im ^ 2 * (Real.exp (t : ℝ) - 1)) := by
    have ia : Integrable (fun p => f (pointFrom z p t) - f z) μ :=
      (hi t).sub (integrable_const _)
    have ib : Integrable (fun p => f (pointFrom z p t) - f z - L (d p)) μ := ia.sub il
    unfold R
    rw [integral_sub ib iq, integral_sub ia il, integral_sub (hi t) (integrable_const _),
      integral_const, probReal_univ, one_smul, el, sub_zero, eq, laplacian_trace hf]
  rw [er, integral_add ih ik, integral_const_mul, integral_const_mul, esq] at hn
  have e4 : (∫ p, Q4 p ∂μ) =
      (∫ p, dx pointFrom z t p ^ 4 ∂μ) + ∫ p, dy pointFrom z t p ^ 4 ∂μ :=
    integral_add (M.integrable_x4 z t) (M.integrable_y4 z t)
  rw [e4] at hn
  exact hn.trans_eq (by ring)

theorem transition_derivative (z : ℍ)
    (h0 : ∀ᵐ p ∂μ, pointFrom z p 0 = z) {f : ℂ → ℝ}
    (hf : ContDiffAt ℝ 2 f (z : ℂ))
    (hfd : ∀ᶠ w in 𝓝 (z : ℂ), DifferentiableAt ℝ f w)
    (hi : ∀ t, Integrable (fun p => f (pointFrom z p t)) μ)
    {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ w : ℍ, ‖f w - f z - fderiv ℝ f (z : ℂ) ((w : ℂ) - z)‖ ≤
      B * ‖(w : ℂ) - z‖ ^ 2) :
    HasDerivWithinAt (fun t : ℝ => ∫ p, f (pointFrom z p t.toNNReal) ∂μ)
      (z.im ^ 2 / 2 * euclideanLaplacian f z) (Ici 0) 0 := by
  let J := fun t : ℝ => z.im ^ 2 * (Real.exp t - 1)
  let T := fun t : ℝ => (∫ p, dx pointFrom z t.toNNReal p ^ 4 ∂μ) +
    ∫ p, dy pointFrom z t.toNNReal p ^ 4 ∂μ
  have hj : HasDerivWithinAt J (z.im ^ 2) (Ici 0) 0 := by
    simpa only [Real.exp_zero, mul_one, J] using
      (((Real.hasDerivAt_exp 0).sub_const 1).const_mul (z.im ^ 2)).hasDerivWithinAt
        (s := Ici (0 : ℝ))
  have hT : HasDerivWithinAt T 0 (Ici 0) 0 := by
    simpa only [zero_add, T] using! (M.fourth_x z).add (M.fourth_y z)
  have ht0 : T 0 = 0 := by
    have hx : (fun p => dx pointFrom z 0 p ^ 4) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [h0] with p hp
      simp [dx, hp]
    have hy : (fun p => dy pointFrom z 0 p ^ 4) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [h0] with p hp
      simp [dy, hp]
    simp only [T, Real.toNNReal_zero, integral_congr_ae hx, integral_congr_ae hy,
      integral_zero, zero_add]
  rw [show z.im ^ 2 / 2 * euclideanLaplacian f z =
    euclideanLaplacian f z / 2 * z.im ^ 2 by ring]
  refine right_derivative_of_moment_bounds (by simp [J]) ht0 hj hT ?_
  intro ε he
  obtain ⟨D, hd⟩ := M.transition_error z hf hfd hi hB ht ε he
  refine ⟨D, fun h hh => ?_⟩
  have hz : (∫ p, f (pointFrom z p 0) ∂μ) = f z := by
    have heq : (fun p => f (pointFrom z p 0)) =ᵐ[μ] fun _ => f z := by
      filter_upwards [h0] with p hp
      rw [hp]
    rw [integral_congr_ae heq, integral_const, probReal_univ, one_smul]
  simpa only [T, J, Real.toNNReal_zero, Real.coe_toNNReal _ hh.le, hz] using hd h.toNNReal

theorem transition_bound (z : ℍ) {f : ℂ → ℝ}
    (hi : ∀ t, Integrable (fun p => f (pointFrom z p t)) μ)
    {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ w : ℍ, ‖f w - f z - fderiv ℝ f (z : ℂ) ((w : ℂ) - z)‖ ≤
      B / z.im ^ 2 * ‖(w : ℂ) - z‖ ^ 2) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ‖(∫ p, f (pointFrom z p h.toNNReal) ∂μ) - f z‖ ≤ h * (2 * B * Real.exp 1) := by
  let t := h.toNNReal
  let L := fderiv ℝ f (z : ℂ)
  let d := displacement pointFrom z t
  obtain ⟨isq, esq⟩ := M.square_moment z t
  obtain ⟨il, el⟩ := M.linear_moment z t L
  have hi' : Integrable (fun p => f (pointFrom z p t) - f z) μ :=
    (hi t).sub (integrable_const _)
  have hn : ‖∫ p, f (pointFrom z p t) - f z - L (d p) ∂μ‖ ≤
      ∫ p, B / z.im ^ 2 * ‖displacement pointFrom z t p‖ ^ 2 ∂μ :=
    norm_integral_le_of_norm_le (isq.const_mul (B / z.im ^ 2)) (Eventually.of_forall fun _ => ht _)
  rw [integral_sub hi' il, integral_sub (hi t) (integrable_const _), integral_const, probReal_univ,
    one_smul, el, sub_zero, integral_const_mul, esq] at hn
  have hexp : Real.exp h - 1 ≤ h * Real.exp 1 := by
    have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-h)) (Real.exp_pos h).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hx
    exact (show Real.exp h - 1 ≤ h * Real.exp h by linarith).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh') hh.le)
  apply hn.trans
  rw [show (t : ℝ) = h from Real.coe_toNNReal h hh.le]
  have hz := z.im_pos
  calc
    _ = 2 * B * (Real.exp h - 1) := by field_simp
    _ ≤ 2 * B * (h * Real.exp 1) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

end BrownianEstimates.PointMoments
end WP.V5.Local.ConformalWitness.AnchoredHull

end

/-! A continuous upper half-plane process on a probability space supplies
the original Brownian law by its Markov property and coordinate moments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

local notation "Q" => OrbitSurface Γ
local notation "Ω" => NativeBrownianPath Γ

local instance : MeasurableSpace Ω := borel Ω
local instance : BorelSpace Ω := ⟨rfl⟩

open BrownianEstimates

omit [DiscreteTopology Γ] in
private theorem lift_test_data {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {pointFrom : ℍ → X → ℝ≥0 → ℍ}
    (hp : ∀ t, Measurable fun p : ℍ × X => pointFrom p.1 p.2 t)
    (v : Q → ℝ) (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ))
    (hs : HasCompactSupport v) :
    let f := realComplexLift Γ v
    (∀ z : ℍ, ∀ᶠ w in 𝓝 (z : ℂ), DifferentiableAt ℝ f w) ∧
    (∀ z t, Integrable (fun p => f (pointFrom z p t)) μ) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ z w : ℍ,
        ‖f w - f z - fderiv ℝ f (z : ℂ) ((w : ℂ) - z)‖ ≤
          B / z.im ^ 2 * ‖(w : ℂ) - z‖ ^ 2 := by
  let f := realComplexLift Γ v
  have hc : Continuous (fun z : ℍ => f z) :=
    continuous_iff_continuousAt.mpr fun w =>
      (hv w).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  have hv' : Continuous v := by
    apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
    have he : v ∘ OrbitSurface.projection Γ = fun z : ℍ => f z := by
      funext w
      exact (realComplexLift_projection Γ v w).symm
    exact he.symm ▸ hc
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hv'
  obtain ⟨B, hB, _, hb⟩ := brownian_uniform_taylor Γ v hv hs
  refine ⟨?_, ?_, B, hB, ?_⟩
  · intro z
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
    exact Eventually.of_forall fun w => (hv w).differentiableAt (by norm_num)
  · intro z t
    have hm : Measurable (fun p => pointFrom z p t) :=
      (hp t).comp (measurable_const.prodMk measurable_id)
    refine Integrable.mono' (integrable_const (μ := μ) C)
      (hc.measurable.comp hm).aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    rw [realComplexLift_projection]
    exact hC _
  · intro z w
    rw [realComplexLift_projection, realComplexLift_projection]
    exact (hb z w).trans_eq (by rw [div_pow]; ring)

omit [DiscreteTopology Γ] in
private theorem transition_lift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (pointFrom : ℍ → X → ℝ≥0 → ℍ) (v : Q → ℝ) (h : ℝ≥0) (z : ℍ) :
    transition μ pointFrom v h z =
      ∫ p, realComplexLift Γ v (pointFrom z p h) ∂μ := by
  unfold transition
  simp_rw [realComplexLift_projection]

/-- Native law from a concrete process. Only the pointwise initial law,
measurability, Markov integrals and displacement moments enter. -/
def NativeBrownianLaw.of_pointMoments (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (pointFrom : ℍ → X → ℝ≥0 → ℍ)
    (trajectory : ℍ → X → NativeBrownianPath Γ)
    (hp : ∀ t, Measurable fun p : ℍ × X => pointFrom p.1 p.2 t)
    (htr : ∀ z, Measurable (trajectory z))
    (hπ : ∀ z p t, OrbitSurface.projection Γ (pointFrom z p t) = trajectory z p t)
    (h0 : ∀ z, ∀ᵐ p ∂μ, pointFrom z p 0 = z)
    (hMarkov : ∀ v : OrbitSurface Γ → ℝ, Continuous v → HasCompactSupport v →
      ∀ z : ℍ, ∀ s : ℝ≥0, ∀ A : Set (NativeBrownianPath Γ),
      MeasurableSet[nativeBrownianFiltration Γ s] A → ∀ h : ℝ≥0,
        (∫ p in trajectory z ⁻¹' A, v (trajectory z p (s + h)) ∂μ) =
          ∫ p in trajectory z ⁻¹' A, transition μ pointFrom v h (pointFrom z p s) ∂μ)
    (hMom : PointMoments μ pointFrom) : NativeBrownianLaw Γ := by
  refine NativeBrownianLaw.of_pointProcess Γ μ pointFrom trajectory hp htr hπ h0 hMarkov ?_ ?_
  · intro v hv hs z
    obtain ⟨hd, hi, B, hB, ht⟩ := lift_test_data μ hp v hv hs
    simp_rw [transition_lift, nativeBrownianGenerator_projection, upstairsBrownianGenerator]
    have hz := z.im_pos
    exact hMom.transition_derivative z (h0 z) (hv z) (hd z) (hi z)
      (B := B / z.im ^ 2) (by positivity) (ht z)
  · intro v hv hs
    obtain ⟨_, hi, B, hB, ht⟩ := lift_test_data μ hp v hv hs
    refine ⟨2 * B * Real.exp 1, fun h hh hh' z => ?_⟩
    rw [transition_lift, ← realComplexLift_projection Γ v z]
    exact hMom.transition_bound z (hi z) hB.le (ht z) hh hh'

end WP.V5.Local.ConformalWitness.AnchoredHull
