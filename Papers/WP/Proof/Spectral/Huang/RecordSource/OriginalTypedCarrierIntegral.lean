import Papers.WP.Proof.Spectral.Huang.RecordSource.ActualTypedCarrierNN
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalCarrierPatternIntegral
import Papers.WP.Proof.Local.NonsimpleFirstMean.Density
import Papers.WP.Proof.Spectral.Huang.ActualTestLinearity
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes
import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The literal signed original fixed-type carrier formula (J.15). -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut WP.V5.RootRegularity
open WP.V5.NonsimplePatternMean WP.V5.NonsimpleFirstMean
open WP.V5.Stage1.TrueCutRecording WP.V5.OuterAssembly WP.V5.HuangLinearity
open WP.V5.Stage1.CarrierCount WP.V5.Spectral.OriginalCarrierKernel
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

/-- Original fixed-type signed observable, with the original WP source's
actual cusp labels. -/
def originalWPFixedCarrierOrbital (hg : Stable g n) (h a k : ℕ)
    (f : ℝ → ℝ) (T : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  let L := chosenWPLift W₀ g n hg
  let beta := Classical.choose
    (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels_at_lift A hcA W₀ L hg)
  originalTypedCarrierOrbital (A.model g n X) (hcA g n X)
    (L X) (beta X) h a k f T

/-- The WP certificate and the source construction select the same lift
and the same original peripheral labels. -/
theorem original_wp_fixed_carrier_orbital_eq_at_original_labels (hg : Stable g n) (h a k : ℕ)
    (f : ℝ → ℝ) (T : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    originalWPFixedCarrierOrbital A hcA W₀ hg h a k f T X =
      originalTypedCarrierOrbital (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface)
        (Classical.choose
          (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W₀ g n hg) X)
        h a k f T := rfl

open _root_.Classical in
private def originalNativeCarrierIntegral (M : HuangBorderedModuliFamily.{u, v, w} G)
    (g n h a k : ℕ) (hs : Stable h (a + k)) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ p : SlotPattern k,
    ∫ y : PositiveLengths (Fintype.card p.Edge), patternDensity M p h a hs f T g n y
      ∂orderedLengthMeasure (Fintype.card p.Edge) (2 * T)

set_option maxHeartbeats 1800000 in
-- The normalization combines the original carrier readout and the full source measure.
include N Top in
private theorem original_typed_carrier_probability_nonnegative (hst : Stable g n)
    (h₂₀ : (g, n) ≠ (2, 0))
    (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hf₀ : ∀ x, 0 ≤ f x) :
    Integrable (originalWPFixedCarrierOrbital A hcA W₀ hst h a k f T) (wpProbability G g n) ∧
    (∫ X, originalWPFixedCarrierOrbital A hcA W₀ hst h a k f T X ∂wpProbability G g n) =
      originalNativeCarrierIntegral M g n h a k hs f T := by
  classical
  let hLabels := WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W₀ g n hst
  let beta := Classical.choose hLabels
  have hb := Classical.choose_spec hLabels
  have hLaw := actual_typed_carrier_wp_lintegral A hcA W₀ Slices M N Top hst beta hb h₂₀
    h a k hs hk f T B hf hf₀
  let X := originalWPFixedCarrierOrbital A hcA W₀ hst h a k f T
  have hReadout Y : ENNReal.ofReal (X Y) =
      originalTypedCarrierOrbitalNN (A.model g n Y) (hcA g n Y)
        (chosenSourceLift (A.model g n Y).surface) (beta Y) h a k f T :=
    original_typed_carrier_orbital_ofReal W₀ _ _ (SB.regularity g n hst Y) _ (beta Y) h a k f T hf₀
  have hPos Y : 0 ≤ X Y := original_typed_carrier_orbital_nonnegative _ _ _ _ h a k f T hf₀
  have hReadoutIntegral := hLaw.2
  change (∫⁻ Y, originalTypedCarrierOrbitalNN (A.model g n Y) (hcA g n Y)
      (chosenSourceLift (A.model g n Y).surface) (beta Y) h a k f T
      ∂G.wpMeasure g n (fun _ => 0)) = _ at hReadoutIntegral
  have hM : Measurable (fun Y => ENNReal.ofReal (X Y)) := by
    simp_rw [hReadout]
    exact hLaw.1
  have hm : Measurable X := by
    convert hM.ennreal_toReal using 1
    funext Y
    exact (ENNReal.toReal_ofReal (hPos Y)).symm
  have hV : 0 < cuspVolume G g n := by
    by_cases hn : n = 0
    · subst n
      rw [Geometry.cuspVolume_eq_volumeModel P G g 0 hst]
      exact WP.V5.Stage1.ShortTight.volumeModel_closed_pos P g (by unfold Stable at hst; omega)
    · exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hst (by omega)
  have hMass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (cuspVolume G g n) :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hst (fun _ => le_rfl))).symm
  let c := (ENNReal.ofReal (cuspVolume G g n))⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hV).ne'
  let D (p : SlotPattern k) (y : PositiveLengths (Fintype.card p.Edge)) :=
    patternDensity M p h a hs f T g n y
  let Int (p : SlotPattern k) := ∫ y, D p y ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T)
  have hDn (p : SlotPattern k) : ∀ y, 0 ≤ D p y :=
    actual_density_nonnegative W₀ Slices M N p h a hs f T B hf hf₀ g n
  have hDi (p : SlotPattern k) :=
    actual_pattern_density_integrable W₀ Slices M N p h a hs f T B (2 * T) hf
      (mul_nonneg (by norm_num) hf.1) g n
  have hInt (p : SlotPattern k) : 0 ≤ Int p := integral_nonneg (hDn p)
  have hKol : (∫⁻ Y, ENNReal.ofReal (X Y) ∂wpProbability G g n) =
      ENNReal.ofReal (originalNativeCarrierIntegral M g n h a k hs f T) := by
    rw [wpProbability, lintegral_smul_measure, smul_eq_mul, hMass]
    simp_rw [hReadout]
    rw [hReadoutIntegral]
    change c * _ = ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * ∑ p : SlotPattern k, Int p)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun p _ => hInt p), mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [ofReal_integral_eq_lintegral_ofReal (hDi p) (Filter.Eventually.of_forall (hDn p)),
      ← lintegral_const_mul' c _ hc]
    apply lintegral_congr_ae
    exact Filter.Eventually.of_forall (normalized_pattern_integrand M p h a hs f T g n hV)
  have hXint : Integrable X (wpProbability G g n) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hPos)).mp
      (hKol ▸ ENNReal.ofReal_ne_top)
  refine ⟨hXint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hPos) hXint.aestronglyMeasurable,
    hKol, ENNReal.toReal_ofReal]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun p _ => hInt p)

include N in
private theorem original_native_carrier_eq_printed (h a k : ℕ) (hs : Stable h (a + k))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    originalNativeCarrierIntegral M g n h a k hs f T =
      huangCarrierIntegral G M g n h a k hs f T := by
  classical
  unfold originalNativeCarrierIntegral huangCarrierIntegral
  congr 1
  rw [← Equiv.sum_comp (slotPatternEquivCarrierPattern k)]
  exact Finset.sum_congr rfl
    (fun p _ => native_pattern_integral_eq_original_J15 W₀ Slices M N p hs f T B hf)


set_option maxHeartbeats 1800000 in
-- The signed decomposition compares three integrals on the same dependent fibre.
include N in
private theorem native_carrier_integral_signed_split
    (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    originalNativeCarrierIntegral M g n h a k hs f T =
      originalNativeCarrierIntegral M g n h a k hs (fun x => max (f x) 0) T -
      originalNativeCarrierIntegral M g n h a k hs (fun x => max (-f x) 0) T := by
  classical
  let fp (x : ℝ) := max (f x) 0
  let fq (x : ℝ) := max (-f x) 0
  have hp : HuangTest fp T B := huangTest_pos_part hf
  have hq : HuangTest fq T B := huangTest_neg_part hf
  obtain ⟨_, _, hintrinsic⟩ :=
    WP.V5.Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W₀ Slices M N
  unfold originalNativeCarrierIntegral
  change (k.factorial : ℝ)⁻¹ * _ =
    (k.factorial : ℝ)⁻¹ * (∑ p : SlotPattern k,
      ∫ y, patternDensity M p h a hs fp T g n y
        ∂orderedLengthMeasure (Fintype.card p.Edge) (2 * T)) -
    (k.factorial : ℝ)⁻¹ * (∑ p : SlotPattern k,
      ∫ y, patternDensity M p h a hs fq T g n y
        ∂orderedLengthMeasure (Fintype.card p.Edge) (2 * T))
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [← integral_sub
    (actual_pattern_density_integrable W₀ Slices M N p h a hs fp T B (2 * T) hp
      (mul_nonneg (by norm_num) hp.1) g n)
    (actual_pattern_density_integrable W₀ Slices M N p h a hs fq T B (2 * T) hq
      (mul_nonneg (by norm_num) hq.1) g n)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun y => ?_)
  dsimp only
  let x := (sourceRootLengths p y).val
  have hx : ∀ i, 0 < x i := (sourceRootLengths p y).property
  have hIntP := ((hintrinsic h a k hs hk fp T B hp).2 x hx).1
  have hIntQ := ((hintrinsic h a k hs hk fq T B hq).2 x hx).1
  have hF : huangCarrierFibre G M h a k hs x f T =
      huangCarrierFibre G M h a k hs x fp T - huangCarrierFibre G M h a k hs x fq T := by
    unfold huangCarrierFibre
    simp only [dite_eq_left hx]
    rw [← sub_div, ← integral_sub hIntP hIntQ]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall (fun Y =>
      fillingOrbital_pos_sub_neg (M.realize h a k hs x hx Y) f T))
  unfold patternDensity patternAverage
  change huangCarrierFibre G M h a k hs x f T * _ * _ =
    huangCarrierFibre G M h a k hs x fp T * _ * _ -
      huangCarrierFibre G M h a k hs x fq T * _ * _
  rw [hF, sub_mul, sub_mul]

set_option maxHeartbeats 1800000 in
-- The two signed source terms use the same original label selection and integral law.
include N Top in
/-- The literal signed source equation (J.15) on the genuine normalized WP
law on ambient signatures covered by the existing full-orbifold cutting law,
for each stable original carrier type with an exterior component. Its
root fibre and full weighted boundary volumes are those of the same source
surface, and the original physical slot factorial appears exactly once. -/
theorem original_wp_fixed_carrier_integral_J15 (hst : Stable g n)
    (h₂₀ : (g, n) ≠ (2, 0))
    (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Integrable (originalWPFixedCarrierOrbital A hcA W₀ hst h a k f T) (wpProbability G g n) ∧
    (∫ X, originalWPFixedCarrierOrbital A hcA W₀ hst h a k f T X ∂wpProbability G g n) =
      huangCarrierIntegral G M g n h a k hs f T := by
  classical
  let fp (x : ℝ) := max (f x) 0
  let fq (x : ℝ) := max (-f x) 0
  have hp := original_typed_carrier_probability_nonnegative A hcA W₀ Slices M N Top
    hst h₂₀ h a k hs hk fp T B (huangTest_pos_part hf) (fun _ => le_max_right _ _)
  have hq := original_typed_carrier_probability_nonnegative A hcA W₀ Slices M N Top
    hst h₂₀ h a k hs hk fq T B (huangTest_neg_part hf) (fun _ => le_max_right _ _)
  have hOriginal : originalWPFixedCarrierOrbital A hcA W₀ hst h a k f T =
      fun X => originalWPFixedCarrierOrbital A hcA W₀ hst h a k fp T X -
        originalWPFixedCarrierOrbital A hcA W₀ hst h a k fq T X := by
    funext X
    unfold originalWPFixedCarrierOrbital
    dsimp only
    let beta := Classical.choose
      (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W₀ g n hst)
    have hDiff := original_typed_carrier_orbital_sub W₀ (A.model g n X) (hcA g n X)
      (SB.regularity g n hst X) (chosenSourceLift (A.model g n X).surface) (beta X) h a k fp fq T
    have htest : (fun x => fp x - fq x) = f := (test_eq_pos_sub_neg f).symm
    rw [htest] at hDiff
    exact hDiff
  refine ⟨hOriginal ▸ hp.1.sub hq.1, ?_⟩
  rw [hOriginal, integral_sub hp.1 hq.1, hp.2, hq.2,
    ← native_carrier_integral_signed_split A hcA W₀ Slices M N h a k hs hk f T B hf]
  exact original_native_carrier_eq_printed A hcA W₀ Slices M N h a k hs f T B hf

end WP.V5.Spectral.TypedCarrier
