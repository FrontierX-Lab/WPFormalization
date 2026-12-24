import Papers.WP.Proof.HigherOrder.V5EndpointCommonWindow
import Papers.WP.Proof.Analysis.V5GevreyOneLinearOperations

noncomputable section
namespace WP.Analysis
open Filter PowerSeries

lemma inversePowerTruncation_scale (f : WP.HigherOrder.Series)
    (K : ℕ) (a h : ℝ) (ha : a ≠ 0) :
    inversePowerTruncation (PowerSeries.rescale a f) K (a*h) =
      inversePowerTruncation f K h := by
  unfold inversePowerTruncation
  apply Finset.sum_congr rfl
  intro j _
  rw [PowerSeries.coeff_rescale, mul_pow]
  field_simp

lemma GevreyOneSequence.scale (scale F : ℕ → ℝ) (f : WP.HigherOrder.Series)
    (hF : GevreyOneSequence scale F f) (a : ℝ) (ha : 0 < a) :
    GevreyOneSequence (fun n => a*scale n) F (PowerSeries.rescale a f) := by
  obtain ⟨C,B,c,N,hC,hB,hc,herr⟩ := hF
  refine ⟨C,a*B,c/a,N,hC,mul_pos ha hB,div_pos hc ha,?_⟩
  intro n hn
  have hd := herr n hn
  refine ⟨mul_pos ha hd.1,?_⟩
  intro K hK
  have hwindow : (K:ℝ) ≤ c*scale n := by
    convert hK using 1
    field_simp
  rw [inversePowerTruncation_scale f K a (scale n) ha.ne']
  convert hd.2 K hwindow using 1
  rw [mul_pow,mul_pow]
  field_simp

end WP.Analysis

namespace WP.HigherOrder.V5
open Filter PowerSeries

/-- Literal public zero-instanton re-expansion in g inverse. -/
def actualZeroInstantonGSeries : Series :=
  complexityShift 1 (PowerSeries.rescale (1/2:ℝ) endpointZ)

lemma zero_instanton_genus_gevrey_sequence :
    Analysis.GevreyOneSequence (fun g : ℕ => (g:ℝ)) External.normalizedZeroInstanton
      actualZeroInstantonGSeries := by
  have he := Analysis.GevreyOneSequence.scale _ _ _ normalizedZeroInstanton_gevrey_one_sequence
    (1/2) (by norm_num)
  have hs : Tendsto (fun g : ℕ => (1/2:ℝ)*((2*g-2:ℕ):ℝ)) atTop atTop := by
    have ht := Analysis.scale_add_const_tendsto (fun g : ℕ => (g:ℝ))
      tendsto_natCast_atTop_atTop (-1)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 2] with g hg
    rw [Nat.cast_sub (by omega : 2 ≤ 2*g)]
    push_cast
    ring
  have he' := Analysis.GevreyOneSequence.shift _ _ hs _ he 1
  change Analysis.GevreyOneSequence (fun g : ℕ => (1/2:ℝ)*((2*g-2:ℕ):ℝ)+1)
    External.normalizedZeroInstanton actualZeroInstantonGSeries at he'
  apply Analysis.GevreyOneSequence.congr_scale _ _ _ _ he'
  filter_upwards [eventually_ge_atTop 2] with g hg
  rw [Nat.cast_sub (by omega : 2 ≤ 2*g)]
  push_cast
  ring

end WP.HigherOrder.V5
