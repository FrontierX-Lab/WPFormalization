import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.LocalMeasure
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter Topology UpperHalfPlane
open scoped ENNReal
namespace WP.V5.Stage1.HyperbolicH1

/-- Reciprocal height on the same ACTUAL hyperbolic ball. -/
theorem reciprocal_height_le_on_ball (p z:ℍ) (r:ℝ) (hz:z∈ball p r):
    1/z.im≤Real.exp r/p.im:=by
  have h: p.im≤z.im*Real.exp r:=
    (div_le_iff₀ (Real.exp_pos r)).mp (ball_height_bounds p z r hz).1
  exact (div_le_div_iff₀ z.im_pos p.im_pos).mpr (by nlinarith)

/-- Actual Euclidean coordinate H1 on any subset of a genuine hyp-ball. -/
theorem coordinateH1_ball_le (p:ℍ) (r:ℝ) (A:Set ℍ) (hA:A⊆ball p r):
    coordinateH1 A≤ENNReal.ofReal (p.im*Real.exp (3*r))*
      (Measure.hausdorffMeasure 1:Measure ℍ) A:=by
  rw [coordinateH1_apply]
  have h:=((coe_lipschitzOn_ball p r).mono hA).hausdorffMeasure_image_le
    (d:=1) (by norm_num)
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : 0≤p.im*Real.exp (3*r))]
  simpa only [ENNReal.rpow_one,NNReal.mk] using h

/-- On each genuine ball the weighted coordinate measure is bounded
with factor exp(4r), uniform in the centre and in the Borel subset. -/
theorem weightedCoordinateH1_ball_le (p:ℍ) (r:ℝ) (A:Set ℍ)
    (hAU:A⊆ball p r) (hA:MeasurableSet A):
    weightedCoordinateH1 A≤ENNReal.ofReal (Real.exp (4*r))*
      (Measure.hausdorffMeasure 1:Measure ℍ) A:=by
  rw [weightedCoordinateH1_apply A hA]
  calc
    _≤∫⁻_z in A,ENNReal.ofReal (Real.exp r/p.im) ∂coordinateH1:=
      setLIntegral_mono' hA (fun z hz=>ENNReal.ofReal_le_ofReal (reciprocal_height_le_on_ball p z r (hAU hz)))
    _=ENNReal.ofReal (Real.exp r/p.im)*coordinateH1 A:=by rw [setLIntegral_const]
    _≤ENNReal.ofReal (Real.exp r/p.im)*(ENNReal.ofReal (p.im*Real.exp (3*r))*
        (Measure.hausdorffMeasure 1:Measure ℍ) A):=by
      gcongr
      exact coordinateH1_ball_le p r A hAU
    _=ENNReal.ofReal (Real.exp (4*r))*(Measure.hausdorffMeasure 1:Measure ℍ) A:=by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show 4*r=r+3*r by ring,Real.exp_add]
      field_simp

/-- Countable disjoint local-ball refinement, with NO finite-measure or
uniform lower-height premise on the original Borel set. -/
theorem weightedCoordinateH1_le_exp_mul (r:ℝ) (hr:0<r) (S:Set ℍ) (hS:MeasurableSet S):
    weightedCoordinateH1 S≤ENNReal.ofReal (Real.exp (4*r))*
      (Measure.hausdorffMeasure 1:Measure ℍ) S:=by
  apply measure_apply_le_of_locally_le _ _ _ ?_ S hS
  intro p
  exact ⟨ball p r,isOpen_ball,mem_ball_self hr,weightedCoordinateH1_ball_le p r⟩

/-- EXACT coefficient ONE after radius tends to zero. This is a proved
metric/density inequality, not a conformal-change formula assumed as data. -/
theorem weightedCoordinateH1_le_hyperbolicH1 (S:Set ℍ) (hS:MeasurableSet S):
    weightedCoordinateH1 S≤(Measure.hausdorffMeasure 1:Measure ℍ) S:=by
  have ht:Tendsto (fun r:ℝ=>ENNReal.ofReal (Real.exp (4*r))) (𝓝[>]0) (𝓝 1):=by
    have h:Continuous (fun r:ℝ=>ENNReal.ofReal (Real.exp (4*r))):=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa only [nhdsWithin,mul_zero,Real.exp_zero,ENNReal.ofReal_one] using
      (h.tendsto 0).mono_left inf_le_left
  have hm:=ENNReal.Tendsto.mul_const ht (b:=(Measure.hausdorffMeasure 1:Measure ℍ) S) (Or.inl one_ne_zero)
  have he:∀ᶠr:ℝ in 𝓝[>]0,weightedCoordinateH1 S≤ENNReal.ofReal (Real.exp (4*r))*
      (Measure.hausdorffMeasure 1:Measure ℍ) S:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact weightedCoordinateH1_le_exp_mul r hr S hS
  simpa only [one_mul] using ge_of_tendsto hm he

end WP.V5.Stage1.HyperbolicH1
