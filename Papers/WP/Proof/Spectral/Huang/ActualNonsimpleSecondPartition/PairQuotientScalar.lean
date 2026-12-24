import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairOrbitTransport
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel

/-! The length-weighted actual pair fibre on the original total unmarked
Fricke quotient, with its unchanged bordered WP slice measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option warningAsError true

namespace WP.V5.NSSecond

open Set MeasureTheory ProbabilityTheory
open WP.External WP.External.ShortFillingGeometry WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WordLines
open WP.V5.Local.SamplingCounting WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.ActualSupportRegularity
open scoped UpperHalfPlane MatrixGroups ENNReal

local notation "PairParam" => (CoreGroup × PSL2) × PSL2

private def pairLengthWeight (F : ℝ × ℝ → ℝ≥0∞) (p : PairParam) : ℝ≥0∞ :=
  F (pslWaistLength p.1.2,pslWaistLength p.2)

private theorem measurable_pairLengthWeight (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    Measurable (pairLengthWeight F) :=
  hF.comp ((measurable_pslWaistLength.comp measurable_fst.snd).prodMk
    (measurable_pslWaistLength.comp measurable_snd))

/-- The nonnegative full-core pair moment with the original two primitive
lengths, retaining both ordered slots. -/
def nativeFullCorePairLengthMoment (T : ℝ) (F : ℝ × ℝ → ℝ≥0∞) : CoreGroup → ℝ≥0∞ :=
  nativeFullCorePairIntegral T (pairLengthWeight F)

theorem measurable_nativeFullCorePairLengthMoment (T : ℝ)
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    Measurable (nativeFullCorePairLengthMoment T F) :=
  measurable_nativeFullCorePairIntegral T _ (measurable_pairLengthWeight F hF)

set_option maxHeartbeats 2000000 in
-- Reindexing the two deck integrals as a subtype sum unfolds the canonical pair predicate.
/-- The exact deck integral is over the canonical representatives of the
actual ordered full-core pair classes. -/
theorem nativeFullCorePairLengthMoment_eq_tsum (T : ℝ) (F : ℝ × ℝ → ℝ≥0∞)
    (Γ : CoreGroup) :
    nativeFullCorePairLengthMoment T F Γ =
      ∑' q : CanonicalFullCorePair Γ T,
        F (pslWaistLength (q.val.1 : PSL2), pslWaistLength (q.val.2 : PSL2)) := by
  classical
  let f := (nativeFullCorePairs T).indicator (pairLengthWeight F)
  calc
    _ = ∑' a : Deck Γ.val, ∑' b : Deck Γ.val, f ((Γ,(a : PSL2)),(b : PSL2)) := by
      change (∫⁻ a, ∫⁻ b, f ((Γ,a),b) ∂subgroupCounting Γ.val.val ∂subgroupCounting Γ.val.val) = _
      rw [subgroupCounting_lintegral_eq_tsum Γ.val]
      apply tsum_congr
      intro a
      exact subgroupCounting_lintegral_eq_tsum Γ.val _
    _ = ∑' q : Deck Γ.val × Deck Γ.val, f ((Γ,(q.1 : PSL2)),(q.2 : PSL2)) :=
      (ENNReal.tsum_prod' (f := fun q : Deck Γ.val × Deck Γ.val =>
        f ((Γ, (q.1 : PSL2)), (q.2 : PSL2)))).symm
    _ = _ := by
      let A : Set (Deck Γ.val × Deck Γ.val) :=
        {q | ((Γ,(q.1 : PSL2)),(q.2 : PSL2)) ∈ nativeFullCorePairs T}
      let w (q : Deck Γ.val × Deck Γ.val) :=
        F (pslWaistLength (q.1 : PSL2), pslWaistLength (q.2 : PSL2))
      change _ = ∑' q : A, w q.val
      rw [tsum_subtype]
      apply tsum_congr
      intro q
      by_cases hq : q ∈ A
      · rw [indicator_of_mem hq]
        exact indicator_of_mem
          (show ((Γ, (q.1 : PSL2)), (q.2 : PSL2)) ∈ nativeFullCorePairs T from hq)
          (pairLengthWeight F)
      · rw [indicator_of_notMem hq]
        exact indicator_of_notMem
          (show ((Γ, (q.1 : PSL2)), (q.2 : PSL2)) ∉ nativeFullCorePairs T from hq)
          (pairLengthWeight F)

/-- The full-core fibre is unchanged by replacing the actual deck group
with its conjugate and recanonicalizing each primitive representative. -/
theorem nativeFullCorePairLengthMoment_conjugate (T : ℝ) (F : ℝ × ℝ → ℝ≥0∞)
    (Γ Δ : CoreGroup) (C : PSL2)
    (hC : Γ.val.val.group.map (MulAut.conj C).toMonoidHom = Δ.val.val.group) :
    nativeFullCorePairLengthMoment T F Γ = nativeFullCorePairLengthMoment T F Δ := by
  rw [nativeFullCorePairLengthMoment_eq_tsum T F Γ,nativeFullCorePairLengthMoment_eq_tsum T F Δ]
  let e := canonicalFullCorePairEquiv Γ Δ C hC T
  rw [← e.tsum_eq]
  exact tsum_congr fun q => congrArg F (canonicalFullCorePairEquiv_lengths Γ Δ C hC T q).symm

variable {R : CofiniteSurfaceGroup} {n : ℕ} (ref : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (T : ℝ) (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F)

/-- The genuine Borel test on the same actual unmarked moduli quotient. -/
def fullCorePairTotalScalar : TotalModuli ref Z → ℝ≥0∞ :=
  totalModuliScalar ref (nativeFullCorePairLengthMoment T F)
    (nativeFullCorePairLengthMoment_conjugate T F) Z

include hF in
theorem measurable_fullCorePairTotalScalar : Measurable (fullCorePairTotalScalar ref Z T F) :=
  totalScalar_measurable_of_quotient_borel ref (nativeFullCorePairLengthMoment T F)
    (nativeFullCorePairLengthMoment_conjugate T F)
    (measurable_nativeFullCorePairLengthMoment T F hF) Z (totalQuotientBorel_of_classical ref Z)

theorem fullCorePairTotalScalar_representation (ρ : TotalRepresentation ref Z) :
    fullCorePairTotalScalar ref Z T F (Quot.mk _ ρ) =
      nativeFullCorePairLengthMoment T F (totalRepresentedCoreGroup ref ρ) := rfl

universe u v w

set_option maxHeartbeats 2000000 in
-- The two measure transports elaborate the original length-dependent WP and Fricke types.
/-- The exact full-core statistic integrates identically on the original
WP slice and its actual unmarked joint WP fibre. -/
theorem actual_full_core_pair_wp_slice_lintegral_eq
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource SB g n hs)
    (D : ClassicalBorderedTypeSource S) (T : ℝ) (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F)
    {Z : Set (Fin n)} (L : LengthFace n Z) (J : JointBorderedTypeSource D Z) :
    (∫⁻ X : G.Moduli g n L.val, sameGScalar S D (nativeFullCorePairLengthMoment T F)
        (nativeFullCorePairLengthMoment_conjugate T F) L.val L.nonnegative X
        ∂G.wpMeasure g n L.val) =
      ∫⁻ Y, fullCorePairTotalScalar S.referencePeripheral Z T F Y ∂J.kernel L := by
  let f := fullCorePairTotalScalar S.referencePeripheral Z T F
  let m := moduliSlice S.referencePeripheral L
  have hf : Measurable f := measurable_fullCorePairTotalScalar S.referencePeripheral Z T F hF
  have hm : Measurable m := measurable_moduliSlice S.referencePeripheral L
  let e := D.toOriginal L.val L.nonnegative
  have hEq : G.wpMeasure g n L.val = (D.family.measure L.val L.nonnegative).map e :=
    (D.measure_map L.val L.nonnegative).symm
  have hf' : Measurable (fun X : G.Moduli g n L.val => f (m (e.symm X))) :=
    hf.comp (hm.comp e.symm.measurable)
  change (∫⁻ X, sameGScalar S D (nativeFullCorePairLengthMoment T F)
      (nativeFullCorePairLengthMoment_conjugate T F) L.val L.nonnegative X
      ∂G.wpMeasure g n L.val) = ∫⁻ Y, f Y ∂J.kernel L
  have hRead (X : G.Moduli g n L.val) : sameGScalar S D (nativeFullCorePairLengthMoment T F)
      (nativeFullCorePairLengthMoment_conjugate T F) L.val L.nonnegative X =
        f (m (e.symm X)) :=
    (totalModuliScalar_moduliSlice S.referencePeripheral _ _ L (e.symm X)).symm
  rw [lintegral_congr hRead,hEq,J.kernel_at,lintegral_map hf' e.measurable,lintegral_map hf hm]
  exact lintegral_congr (fun Y => congrArg (f ∘ m) (e.symm_apply_apply Y))

end WP.V5.NSSecond
