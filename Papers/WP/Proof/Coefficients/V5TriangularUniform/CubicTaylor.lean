import Papers.WP.Proof.Coefficients.V5TriangularUniform.LogJets

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows
open scoped Topology

lemma abs_le_endpoint_of_mem_uIcc (θ x : ℝ) (hx : x∈uIcc (0:ℝ) θ) : |x| ≤ |θ| := by
  have hlo : -|θ| ≤ min (0:ℝ) θ := le_min (by linarith [abs_nonneg θ]) (neg_abs_le θ)
  have hhi : max (0:ℝ) θ ≤ |θ| := max_le (abs_nonneg θ) (le_abs_self θ)
  exact abs_le.mpr ⟨hlo.trans hx.1,hx.2.trans hhi⟩

/-- A cubic Taylor bound needing existence/boundedness of the third derivative,
with no continuity of that highest derivative assumed. -/
lemma cubic_error_of_third_deriv (f : ℝ→ℂ) (θ D : ℝ) (hD : 0 ≤ D)
    (h0 : ∀ x∈uIcc (0:ℝ) θ,DifferentiableAt ℝ f x)
    (h1 : ∀ x∈uIcc (0:ℝ) θ,DifferentiableAt ℝ (deriv f) x)
    (h2 : ∀ x∈uIcc (0:ℝ) θ,DifferentiableAt ℝ (iteratedDeriv 2 f) x)
    (h3 : ∀ x∈uIcc (0:ℝ) θ,‖iteratedDeriv 3 f x‖ ≤ D) :
    ‖f θ-f 0-(θ:ℂ)*deriv f 0-((θ:ℂ)^2/2)*iteratedDeriv 2 f 0‖ ≤ D*|θ|^3 := by
  let S : Set ℝ := uIcc (0:ℝ) θ
  have hS : Convex ℝ S := convex_uIcc 0 θ
  have hs0 : (0:ℝ)∈S := left_mem_uIcc
  have hsθ : θ∈S := right_mem_uIcc
  have hd2 (x : ℝ) (hx : x∈S) :
      HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    simpa only [iteratedDeriv_succ] using (h2 x hx).hasDerivAt
  have hb2 (x : ℝ) (hx : x∈S) :
      ‖iteratedDeriv 2 f x-iteratedDeriv 2 f 0‖ ≤ D*|x| := by
    have hh := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hd2 y hy).hasDerivWithinAt) (fun y hy => h3 y hy) hs0 hx
    simpa only [Real.norm_eq_abs,sub_zero] using hh
  let q1 : ℝ→ℂ := fun x => deriv f x-deriv f 0-(x:ℂ)*iteratedDeriv 2 f 0
  have hd1 (x : ℝ) (hx : x∈S) : HasDerivAt q1
      (iteratedDeriv 2 f x-iteratedDeriv 2 f 0) x := by
    have hc : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) x := Complex.ofRealCLM.hasDerivAt
    have hh := ((h1 x hx).hasDerivAt.sub_const (deriv f 0)).sub
      (hc.mul_const (iteratedDeriv 2 f 0))
    convert hh using 1
    simp only [iteratedDeriv_succ,iteratedDeriv_zero,one_mul]
  have hq1 (x : ℝ) (hx : x∈S) : ‖q1 x‖ ≤ D*|θ|^2 := by
    have hh := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C:=D*|θ|)
      (fun y hy => (hd1 y hy).hasDerivWithinAt)
      (fun y hy => (hb2 y hy).trans (mul_le_mul_of_nonneg_left (abs_le_endpoint_of_mem_uIcc θ y hy) hD)) hs0 hx
    have hq0 : q1 0=0 := by simp [q1]
    rw [hq0,sub_zero,Real.norm_eq_abs,sub_zero] at hh
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left (abs_le_endpoint_of_mem_uIcc θ x hx) (mul_nonneg hD (abs_nonneg θ))])
  let q0 : ℝ→ℂ := fun x => f x-f 0-(x:ℂ)*deriv f 0-((x:ℂ)^2/2)*iteratedDeriv 2 f 0
  have hd0 (x : ℝ) (hx : x∈S) : HasDerivAt q0 (q1 x) x := by
    have hc : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) x := Complex.ofRealCLM.hasDerivAt
    have hh := (((h0 x hx).hasDerivAt.sub_const (f 0)).sub (hc.mul_const (deriv f 0))).sub
      ((hc.pow 2).div_const 2 |>.mul_const (iteratedDeriv 2 f 0))
    convert hh using 1
    dsimp only [q1]
    ring
  have hh := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hd0 y hy).hasDerivWithinAt) hq1 hs0 hsθ
  have hq00 : q0 0=0 := by simp [q0]
  rw [hq00,sub_zero,Real.norm_eq_abs,sub_zero] at hh
  change ‖q0 θ‖ ≤ _
  exact hh.trans_eq (by ring)

end WP.V5.CoefficientsVolume.TriangularUniform
