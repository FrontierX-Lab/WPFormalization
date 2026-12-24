import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.Limits

/-! Original native N-indexed conclusions. At N=0 we extend only the scalar
TV sequence by zero; no finite-tree probability law at size zero is created.
Every positive size is the SAME actual marked-tree full-prefix pushforward,
with its early-tip cemetery and complete off-path trees. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.GrowingPrefixTV
open Common Common.Followup

theorem finitePrefixProbability_original_pushforward (θ : SpineType) (N h : ℕ) (hN : 0<N) :
    (finitePrefixProbability θ N hN h).toMeasure=
      (fixedSizeMarkedTreeMeasure θ.val N).map (actualPrefixCode h) := by
  change finiteActualPrefixLaw θ.val N h=_
  exact (finiteActualPrefixLaw_pushforward θ.val N h).symm

theorem infinitePrefixProbability_original_source (θ : SpineType) (S : ClassicalSpineSource θ) (h : ℕ) :
    (infinitePrefixProbability θ h).toMeasure=
      S.probability.map (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h)) := by
  change (prefixMeasure h θ.val).map Sum.inr=_
  calc
    _ = (S.probability.map (fun w => takePrefix h w.val)).map Sum.inr :=
      congrArg (fun μ : Measure (PrefixData h) => μ.map (Sum.inr : PrefixData h → FullPrefixCarrier h))
        (S.cylinders h).symm
    _ = _ := Measure.map_map measurable_inr (measurable_spinePrefix θ h)

def nativePrefixTV (θ : SpineType) (N h : ℕ) : ℝ :=
  if hN : 0<N then prefixTV θ N hN h else 0

theorem nativePrefixTV_positive (θ : SpineType) (N h : ℕ) (hN : 0<N) :
    nativePrefixTV θ N h=prefixTV θ N hN h := dite_eq_left hN

theorem nativePrefixTV_shift (θ : SpineType) (h : ℕ→ℕ) :
    (fun n => nativePrefixTV θ (n+1) (h (n+1)))=positiveSizeTV θ h := by
  funext n
  exact nativePrefixTV_positive θ (n+1) (h (n+1)) (by omega)

theorem native_prefix_tv_expectation_identity (θ : SpineType) (N h : ℕ) (hN : 0<N) :
    nativePrefixTV θ N h=
      1-∫ p,(min (prefixRNDensity θ.val N h p) 1).toReal ∂prefixMeasure h θ.val := by
  rw [nativePrefixTV_positive θ N h hN]
  exact actual_prefix_tv_expectation_identity θ N hN h

theorem limsup_successor (f : ℕ→ℝ) :
    Filter.limsup (fun n => f (n+1)) atTop=Filter.limsup f atTop := by
  change Filter.limsup (f ∘ fun n => n+1) atTop=Filter.limsup f atTop
  rw [Filter.limsup_comp,Filter.map_add_atTop_eq_nat]

theorem depth_scale_eq_div_sqrt (h N : ℕ) :
    (h:ℝ)*(N:ℝ)^(-((1:ℝ)/2))=(h:ℝ)/Real.sqrt (N:ℝ) := by
  rw [Real.rpow_neg (Nat.cast_nonneg N),←Real.sqrt_eq_rpow,div_eq_mul_inv]

/-- Whole original growing-prefix statement. The SAME universal C precedes
all fixed initial types (including zero) and δ. No varying θ_N initial
relative-denominator bound, monotone depth or positive-depth assumption. -/
theorem actual_native_growing_prefix_comparison :
    ∃ C : ℝ,0<C ∧
      (∀ θ : SpineType,∀ δ : ℝ,0<δ → δ≤1 →
        Filter.limsup (fun N => nativePrefixTV θ N (floorSqrtDepth δ N)) atTop≤C*δ) ∧
      (∀ θ : SpineType,∀ h : ℕ→ℕ,
        Tendsto (fun N => (h N:ℝ)/Real.sqrt (N:ℝ)) atTop (𝓝 0) →
          Tendsto (fun N => nativePrefixTV θ N (h N)) atTop (𝓝 0)) := by
  obtain ⟨C,hC,hbound⟩:=growing_prefix_delta_limsup
  refine ⟨C,hC,?_,?_⟩
  · intro θ δ hδ hδ1
    have h:=hbound θ δ hδ hδ1
    rw [←nativePrefixTV_shift] at h
    rw [limsup_successor (fun N => nativePrefixTV θ N (floorSqrtDepth δ N))] at h
    exact h
  · intro θ h hh
    have hs : Tendsto (fun N : ℕ => (h N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) atTop (𝓝 0) := by
      simpa only [depth_scale_eq_div_sqrt] using hh
    apply (tendsto_add_atTop_iff_nat 1).mp
    rw [nativePrefixTV_shift]
    exact growing_prefix_TV_tendsto_zero θ h hs

end WP.V5.Brownian.BC.GrowingPrefixTV
