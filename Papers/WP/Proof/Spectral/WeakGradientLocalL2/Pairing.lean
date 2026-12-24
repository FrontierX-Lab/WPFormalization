import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace WP.V5.Spectral.WeakL2Closed

/-- Test pairing is the genuine Hilbert L2 inner product, on the SAME
measure and raw representatives. The test is real, the unknown complex. -/
lemma real_test_pairing_eq_inner {X:Type*}[MeasurableSpace X]
 (μ:Measure X)(f:X→ℂ)(hf:MemLp f 2 μ)(phi:X→ℝ)
 (hp:MemLp (fun x=>(phi x:ℂ)) 2 μ):
 (∫x,f x*(phi x:ℂ) ∂μ)=
   inner ℂ (hp.toLp (fun x=>(phi x:ℂ))) (hf.toLp f):=by
 rw [L2.inner_def]
 apply integral_congr_ae
 filter_upwards [hp.coeFn_toLp,hf.coeFn_toLp] with x hx hy
 simp only [hx,hy,RCLike.inner_apply,Complex.conj_ofReal]

/-- Strong L2 convergence gives the actual complex test-pairing limit;
no pointwise convergence or totalized summation is used. -/
theorem test_pairing_tendsto {X:Type*}[MeasurableSpace X]
 (μ:Measure X)(f:ℕ→X→ℂ)(g:X→ℂ)
 (hf:∀i,MemLp (f i) 2 μ)(hg:MemLp g 2 μ)
 (h:Tendsto (fun i=>(hf i).toLp (f i)) atTop (nhds (hg.toLp g)))
 (phi:X→ℝ)(hp:MemLp (fun x=>(phi x:ℂ)) 2 μ):
 Tendsto (fun i=>∫x,f i x*(phi x:ℂ) ∂μ) atTop
   (nhds (∫x,g x*(phi x:ℂ) ∂μ)):=by
 have hseq:∀i,(∫x,f i x*(phi x:ℂ) ∂μ)=
   inner ℂ (hp.toLp (fun x=>(phi x:ℂ))) ((hf i).toLp (f i)):=
   fun i=>real_test_pairing_eq_inner μ (f i) (hf i) phi hp
 have hlim:=real_test_pairing_eq_inner μ g hg phi hp
 simp_rw [hseq,hlim]
 exact tendsto_const_nhds.inner h

end WP.V5.Spectral.WeakL2Closed
