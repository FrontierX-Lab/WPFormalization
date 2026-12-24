import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairCoreBorel
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairKernel
import Papers.WP.Proof.Local.ActualCutFibres.ImageBorel

/-! Weighted Borel counting of the pairs that jointly fill an actual core. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.NSSecond

open Set MeasureTheory ProbabilityTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordLines
open WP.V5.Local.SamplingCounting WP.V5.Local.FN WP.V5.Local.BorderedSource WP.V5.ActualCutFibres
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped ENNReal

private abbrev CorePairParameter := (CoreGroup × PSL2) × PSL2

private def corePairRaw (p : CorePairParameter) : (SurfaceGroup × PSL2) × PSL2 :=
  ((p.1.1.val,p.1.2),p.2)

private def corePairAxes (p : CorePairParameter) : Fin 2 → PSL2 :=
  Fin.cons p.1.2 (fun _ => p.2)

private theorem measurable_corePairRaw : Measurable corePairRaw :=
  ((measurable_subtype_coe.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd

private theorem measurable_corePairAxes : Measurable corePairAxes := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst.snd
  · exact measurable_snd

/-- The finite-core test uses exactly the two ordered nonsimple classes
and the hull of their original actual axes. -/
def nativeFullCorePairs (T : ℝ) : Set CorePairParameter :=
  {p | corePairRaw p ∈ nativeIntersectingClassPairs T ∧
    componentCoreFull p.1.1.val (exactAxisWords (corePairAxes p))}

theorem measurableSet_nativeFullCorePairs (T : ℝ) :
    MeasurableSet (nativeFullCorePairs T) := by
  let E := corePairRaw ⁻¹' nativeIntersectingClassPairs T
  have hE : MeasurableSet E :=
    (measurableSet_nativeIntersectingClassPairs T).preimage measurable_corePairRaw
  have hMem (p : E) (i : Fin 2) :
      corePairAxes p.val i ∈ p.val.1.1.val.val.group := by
    have hp : corePairRaw p.val ∈ nativeIntersectingClassPairs T := p.property
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hp.1.1.1
    · exact hp.2.1.1.1
  have hAx (p : E) (i : Fin 2) : IsAxial (corePairAxes p.val i) := by
    have hp : corePairRaw p.val ∈ nativeIntersectingClassPairs T := p.property
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hp.1.2.1
    · exact hp.2.1.2.1
  have hF := measurableSet_componentCoreFull_exactAxes
    (fun p : E => p.val.1.1.val)
    ((measurable_subtype_coe.comp measurable_fst.fst).comp measurable_subtype_coe)
    (fun p : E => corePairAxes p.val) (measurable_corePairAxes.comp measurable_subtype_coe)
    hMem hAx (fun p => p.val.1.1.property)
  have hImage := (MeasurableEmbedding.subtype_coe hE).measurableSet_image.mpr hF
  convert hImage using 1
  ext p
  constructor
  · rintro ⟨hp,hFull⟩
    exact ⟨⟨p,hp⟩,hFull,rfl⟩
  · rintro ⟨q,hFull,rfl⟩
    exact ⟨q.property,hFull⟩

/-- Ordered nonnegative pair mass on the actual finite-core group. -/
def nativeFullCorePairIntegral (T : ℝ) (F : CorePairParameter → ℝ≥0∞)
    (Γ : CoreGroup) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ b, (nativeFullCorePairs T).indicator F ((Γ,a),b)
    ∂subgroupCounting Γ.val.val ∂subgroupCounting Γ.val.val

theorem measurable_nativeFullCorePairIntegral (T : ℝ)
    (F : CorePairParameter → ℝ≥0∞) (hF : Measurable F) :
    Measurable (nativeFullCorePairIntegral T F) := by
  have hInner := (hF.indicator (measurableSet_nativeFullCorePairs T)).lintegral_kernel_prod_right'
    (κ := subgroupCountingKernel.comap
      (fun p : CoreGroup × PSL2 => p.1.val) (measurable_subtype_coe.comp measurable_fst))
  exact hInner.lintegral_kernel_prod_right'
    (κ := subgroupCountingKernel.comap Subtype.val measurable_subtype_coe)

/-- The weighted full-core pair count is Borel on the original total raw
bordered holonomy family, including its full boundary-length parameter. -/
theorem measurable_rawFullCorePairIntegral {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Z : Set (Fin n)) (T : ℝ)
    (F : CorePairParameter → ℝ≥0∞) (hF : Measurable F) :
    @Measurable (TotalRepresentation P Z) ℝ≥0∞
      (borel (TotalRepresentation P Z)) inferInstance
      (fun ρ => nativeFullCorePairIntegral T F (totalRepresentedCoreGroup P ρ)) :=
  (measurable_nativeFullCorePairIntegral T F hF).comp (totalGroupMapBorel_proved P Z)

end WP.V5.NSSecond
