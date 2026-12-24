import Papers.WP.Proof.Spectral.Huang.Mean.TraceApproximationScalars

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CriticalMeanProof
open Set Filter Real
open scoped _root_.Topology

def testQuotient (ψ : ℝ → ℝ) (x : ℝ) : ℝ := ψ x/x

lemma testQuotient_exceptional (ψ : ℝ → ℝ) (hψ : ExceptionalTest ψ) :
    ExceptionalTest (testQuotient ψ) := by
  have hs : Function.support (testQuotient ψ)⊆Function.support ψ := by
    intro x hx
    by_contra h
    have hz : ψ x=0 := by simpa only [Function.mem_support,not_not] using h
    simp only [Function.mem_support,testQuotient,hz,zero_div,ne_eq,not_true_eq_false] at hx
  refine ⟨?_,hψ.2.1.mono hs,(closure_mono hs).trans hψ.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x<1
  · have he : (testQuotient ψ)=ᶠ[𝓝 x](fun _ : ℝ=>0) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [testQuotient,exceptionalTest_zero_below_one ψ hψ y hy.le,zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hψ.1.contDiffAt.div contDiffAt_id (by dsimp;linarith)

lemma testQuotient_cancel (ψ : ℝ → ℝ) (hψ : ExceptionalTest ψ) :
    (fun x : ℝ=>x*testQuotient ψ x)=ψ := by
  funext x
  by_cases hx : x=0
  · subst x
    simp only [testQuotient,zero_mul,exceptionalTest_zero_below_one ψ hψ 0 (by norm_num)]
  · dsimp only [testQuotient]
    field_simp

end WP.V5.Spectral.CriticalMeanProof
