import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.SegmentConvolutionAlgebra

/-! The convolution of an entire normalized order-zero Bessel solution solves
an ordinary constant-coefficient equation. All hypotheses are generic ODE data;
the actual critical Bessel function is instantiated separately. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP.Analysis.PainleveBorel Set MeasureTheory

lemma segment_bessel_convolution_second (f:ℂ→ℂ) (k:ℂ)
    (hf:Differentiable ℂ f) (hf0:f 0=1) (hdf0:deriv f 0=0)
    (hode:∀z:ℂ,z*deriv (deriv f) z+deriv f z+k*z*f z=0) (z:ℂ) :
    2*deriv f z+segmentConvolution (deriv f) (deriv f) z+
      k*segmentConvolution f f z=0 := by
  have hdf:Differentiable ℂ (deriv f):=fun w=>(hf.analyticAt w).deriv.differentiableAt
  let w:ℂ→ℂ:=fun v=>v*deriv f v
  have hw:Differentiable ℂ w:=differentiable_id.mul hdf
  have hwd:deriv w=fun v=>-k*(v*f v) := by
    funext v
    rw [show deriv w v=deriv f v+v*deriv (deriv f) v by
      exact (by simpa only [w,Pi.mul_def,id_eq,one_mul] using ((hasDerivAt_id v).mul (hdf v).hasDerivAt).deriv)]
    linear_combination hode v
  have hd1:=entire_segment_convolution_hasDerivAt w f hw hf z
  have hd2:=entire_segment_convolution_hasDerivAt_left w f hw hf z
  rw [hf0,mul_one] at hd1
  rw [hwd] at hd2
  have hw0:w 0=0:=by simp [w]
  rw [hw0,zero_mul,zero_add,segment_convolution_const_mul,
    segment_convolution_weight_self f hf.continuous] at hd2
  have he:=hd1.unique hd2
  change z*deriv f z+segmentConvolution (fun v=>v*deriv f v) (deriv f) z=_ at he
  rw [segment_convolution_weight_self (deriv f) hdf.continuous] at he
  by_cases hz:z=0
  · subst z
    simp [hdf0,segmentConvolution]
  · apply (mul_left_cancel₀ hz)
    linear_combination 2*he

lemma segment_bessel_convolution_hasDerivAt (f:ℂ→ℂ)
    (hf:Differentiable ℂ f) (hf0:f 0=1) (z:ℂ) :
    HasDerivAt (segmentConvolution f f)
      (f z+segmentConvolution (deriv f) f z) z := by
  simpa only [hf0,one_mul] using entire_segment_convolution_hasDerivAt_left f f hf hf z

lemma segment_bessel_convolution_first_hasDerivAt (f:ℂ→ℂ) (k:ℂ)
    (hf:Differentiable ℂ f) (hf0:f 0=1) (hdf0:deriv f 0=0)
    (hode:∀z:ℂ,z*deriv (deriv f) z+deriv f z+k*z*f z=0) (z:ℂ) :
    HasDerivAt (fun v=>f v+segmentConvolution (deriv f) f v)
      (-k*segmentConvolution f f z) z := by
  have hdf:Differentiable ℂ (deriv f):=fun w=>(hf.analyticAt w).deriv.differentiableAt
  have hd:=(hf z).hasDerivAt.add (entire_segment_convolution_hasDerivAt (deriv f) f hdf hf z)
  rw [hf0,mul_one] at hd
  convert hd using 1
  have he:=segment_bessel_convolution_second f k hf hf0 hdf0 hode z
  linear_combination -he

end WP.V5.Brownian.StationaryAnalytic
