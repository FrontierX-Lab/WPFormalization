import Papers.WP.Proof.Spectral.PattersonSullivan.PoincareOrbitSeries
import Papers.WP.Proof.Spectral.PattersonSullivan.CenteredKernelDerivatives
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Uniform real-coordinate bounds on orbital summands and their first two
derivatives, on an open ball about each physical point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.PattersonSullivan

private def positiveLift (z : ℂ) : ℍ := if hz : 0 < z.im then ⟨z,hz⟩ else UpperHalfPlane.I

private theorem positiveLift_eq {z : ℂ} (hz : 0 < z.im) : positiveLift z = ⟨z,hz⟩ := by
  simp [positiveLift,hz]

private theorem continuousAt_positiveLift {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt positiveLift z := by
  apply UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
  have hN : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)
  have hEq : (fun w : ℂ => w) =ᶠ[𝓝 z] ((↑) : ℍ → ℂ) ∘ positiveLift := by
    filter_upwards [hN] with w hw
    rw [Function.comp_apply,positiveLift_eq hw]
  exact continuousAt_id.congr_of_eventuallyEq hEq.symm

theorem exists_small_ball_height_distance {z : ℂ} (hz : 0 < z.im) :
    ∃ r : ℝ, 0 < r ∧ ∃ R : ℝ, ∀ w ∈ ball z r,
      z.im/2 < w.im ∧ dist UpperHalfPlane.I (positiveLift w) ≤ R := by
  let R := dist UpperHalfPlane.I (positiveLift z)+1
  have hCont : ContinuousAt (fun w : ℂ => dist UpperHalfPlane.I (positiveLift w)) z :=
    continuousAt_const.dist (continuousAt_positiveLift hz)
  have hN₁ : ∀ᶠ w : ℂ in 𝓝 z, z.im/2 < w.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (half_lt_self hz))
  have hN₂ : ∀ᶠ w : ℂ in 𝓝 z, dist UpperHalfPlane.I (positiveLift w) < R :=
    hCont.eventually (gt_mem_nhds (lt_add_of_pos_right _ one_pos))
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hN₁.and hN₂)
  exact ⟨r,hr,R,fun w hw => ⟨(he hw).1,(he hw).2.le⟩⟩

def planeOrbitKernel (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G) (z : ℂ) : ℝ :=
  centeredKernel (g • UpperHalfPlane.I) s z

def planeOrbitGradient (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  centeredGradient (g • UpperHalfPlane.I) s z

def planeOrbitHessian (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  centeredHessian (g • UpperHalfPlane.I) s z

def baseOrbitWeight (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G) : ℝ :=
  Real.exp (-s*dist UpperHalfPlane.I (g • UpperHalfPlane.I))

theorem baseOrbitWeight_summable {G : Subgroup SL(2,ℝ)} {s : ℝ} (hS : liftPoincareConverges G s) :
    Summable (baseOrbitWeight G s) := hS

theorem exists_orbitKernel_majorants {z : ℂ} (hz : 0 < z.im) {s : ℝ} (hs : 0 ≤ s)
    (G : Subgroup SL(2,ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C₀ C₁ C₂ : ℝ, ∀ w ∈ ball z r, 0 < w.im ∧
      ∀ g : G, ‖planeOrbitKernel G s g w‖ ≤ C₀*baseOrbitWeight G s g ∧
        ‖planeOrbitGradient G s g w‖ ≤ C₁*baseOrbitWeight G s g ∧
        ‖planeOrbitHessian G s g w‖ ≤ C₂*baseOrbitWeight G s g := by
  obtain ⟨r,hr,R,hBall⟩ := exists_small_ball_height_distance hz
  let C := (2:ℝ)^s * Real.exp (s*R)
  let D := 6*s+4*s*(s+1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨r,hr,C,(2*s)/(z.im/2)*C,D/(z.im/2)^2*C,?_⟩
  intro w hw
  obtain ⟨hHeight,hDist⟩ := hBall w hw
  have hw₀ : 0 < w.im := (half_pos hz).trans hHeight
  refine ⟨hw₀,fun g => ?_⟩
  have hK : planeOrbitKernel G s g w ≤ C * baseOrbitWeight G s g := by
    rw [positiveLift_eq hw₀] at hDist
    exact orbitKernel_ball_bound G hs g ⟨w,hw₀⟩ hDist
  have hK₀ : 0 ≤ planeOrbitKernel G s g w :=
    (coshPoincareKernel_pos s (centerNormalize_mem _ hw₀)).le
  refine ⟨by simpa only [Real.norm_of_nonneg hK₀] using hK,?_,?_⟩
  · calc
      _ ≤ 2*s*planeOrbitKernel G s g w/w.im :=
        norm_centeredGradient_bound _ hs hw₀
      _ = (2*s/w.im)*planeOrbitKernel G s g w := by ring
      _ ≤ ((2*s)/(z.im/2))*(C * baseOrbitWeight G s g) := mul_le_mul
        (div_le_div_of_nonneg_left (by positivity) (half_pos hz) hHeight.le) hK hK₀
        (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ D*planeOrbitKernel G s g w/w.im^2 :=
        norm_centeredHessian_bound _ hs hw₀
      _ = (D/w.im^2)*planeOrbitKernel G s g w := by ring
      _ ≤ (D/(z.im/2)^2)*(C*baseOrbitWeight G s g) := mul_le_mul
        (div_le_div_of_nonneg_left hD (sq_pos_of_pos (half_pos hz))
          (pow_le_pow_left₀ (half_pos hz).le hHeight.le 2))
        hK hK₀ (div_nonneg hD (sq_nonneg _))
      _ = _ := by ring

def planeOrbitPotential (G : Subgroup SL(2,ℝ)) (s : ℝ) (z : ℂ) : ℝ :=
  ∑' g, planeOrbitKernel G s g z

def summedOrbitGradient (G : Subgroup SL(2,ℝ)) (s : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  ∑' g, planeOrbitGradient G s g z

def summedOrbitHessian (G : Subgroup SL(2,ℝ)) (s : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ∑' g, planeOrbitHessian G s g z

theorem planeOrbitPotential_hasFDerivAt {G : Subgroup SL(2,ℝ)} {s : ℝ}
    (hs : 0 ≤ s) (hS : liftPoincareConverges G s) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (planeOrbitPotential G s) (summedOrbitGradient G s z) z := by
  obtain ⟨r,hr,C₀,C₁,C₂,hmaj⟩ := exists_orbitKernel_majorants hz hs G
  let U := ball z r
  have hzU : z ∈ U := mem_ball_self hr
  have h₀ := (baseOrbitWeight_summable hS).mul_left C₀
  have h₁ := (baseOrbitWeight_summable hS).mul_left C₁
  have hStart : Summable (fun g => planeOrbitKernel G s g z) :=
    .of_norm_bounded h₀ (fun g => ((hmaj z hzU).2 g).1)
  have hd (g : G) (w : ℂ) (hw : w ∈ U) :
      HasFDerivAt (planeOrbitKernel G s g) (planeOrbitGradient G s g w) w :=
    centeredKernel_hasFDerivAt _ _ (hmaj w hw).1
  have hBound (g : G) (w : ℂ) (hw : w ∈ U) :
      ‖planeOrbitGradient G s g w‖ ≤ C₁*baseOrbitWeight G s g := ((hmaj w hw).2 g).2.1
  exact hasFDerivAt_tsum_of_isPreconnected h₁ isOpen_ball (convex_ball z r).isPreconnected
    hd hBound hzU hStart hzU

theorem summedOrbitGradient_hasFDerivAt {G : Subgroup SL(2,ℝ)} {s : ℝ}
    (hs : 0 ≤ s) (hS : liftPoincareConverges G s) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (summedOrbitGradient G s) (summedOrbitHessian G s z) z := by
  obtain ⟨r,hr,C₀,C₁,C₂,hmaj⟩ := exists_orbitKernel_majorants hz hs G
  let U := ball z r
  have hzU : z ∈ U := mem_ball_self hr
  have h₁ := (baseOrbitWeight_summable hS).mul_left C₁
  have h₂ := (baseOrbitWeight_summable hS).mul_left C₂
  have hStart : Summable (fun g => planeOrbitGradient G s g z) :=
    .of_norm_bounded h₁ (fun g => ((hmaj z hzU).2 g).2.1)
  have hd (g : G) (w : ℂ) (hw : w ∈ U) :
      HasFDerivAt (planeOrbitGradient G s g) (planeOrbitHessian G s g w) w :=
    centeredGradient_hasFDerivAt _ _ (hmaj w hw).1
  have hBound (g : G) (w : ℂ) (hw : w ∈ U) :
      ‖planeOrbitHessian G s g w‖ ≤ C₂*baseOrbitWeight G s g := ((hmaj w hw).2 g).2.2
  exact hasFDerivAt_tsum_of_isPreconnected h₂ isOpen_ball (convex_ball z r).isPreconnected
    hd hBound hzU hStart hzU

#print axioms planeOrbitPotential_hasFDerivAt
#print axioms summedOrbitGradient_hasFDerivAt

end WP.V5.Spectral.PattersonSullivan
