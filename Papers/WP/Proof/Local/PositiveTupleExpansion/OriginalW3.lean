import Papers.WP.Proof.Local.ActualFiniteDensityMean.Parts
import Papers.WP.Proof.Local.PositiveTupleExpansion.CarrierIndependent
import Papers.WP.Proof.Local.SourceRootFunctional.Actual
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.W8

/-! Corrected Proposition W.3 on the original source. Its deterministic
carrier sum and WP mean use the same physical supports and signed test. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.CyclicModels

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierIntegrability WP.V5.Local.CarrierPartition
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.SupportConjugation
open WP.V5.Local.SupportEquivalence
open WP.V5.Local.SupportEvent WP.V5.Local.ClusterBoundaries WP.V5.Stage1.FinitePrimitive
open WP.V5.Local.FilledComponent WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.CyclicUnfold
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof WP.V5.Local.AnnularBorel
open WP.V5.RawFibre WP.V5.RootFunctional WP.V5.NativeRootBudget
open WP.V5.AnnularMean WP.V5.OuterSigned

section Carrier

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))

/-- The signed frame contribution of all original tuples whose full
nonannular support has precisely this physical carrier image. -/
def originalCarrierSignedFibre (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ)
    (Y : CarrierImage B hc SP) : ℝ :=
  ∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j
    (ambientPhysicalTupleSubset B hc h SP Y.val j)
    (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) f fr
    ∂frameMeasure (sourceGroup B.surface h)

include l in
/-- This actual summand is the full signed `I_f(Y)` on its complete
carrier cover, for every physical presentation of the carrier. -/
theorem originalCarrierSignedFibre_eq_cover (Y : CarrierImage B hc SP)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : SupportCluster B hc h W D) (hY : Y.val = filledInterior B hc h W D SP s)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (f : (Fin j → PSL2) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    originalCarrierSignedFibre B hc h SP R j f Y = carrierFrameIntegral B hc h SP W D s R j f := by
  classical
  unfold originalCarrierSignedFibre
  have he := congrArg (fun U => ambientPhysicalTupleSubset B hc h SP U j) hY
  calc
    _ = ∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j
          (ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j)
          (ambientPhysicalTupleSubset_invariant B hc h SP (filledInterior B hc h W D SP s) j) f fr
          ∂frameMeasure (sourceGroup B.surface h) := by
      apply integral_congr_ae
      filter_upwards [] with fr
      unfold signedQuotientTupleSum
      congr 1
      · rw [quotientTupleSum_eq_of_subset_eq _ R j _ _ _ _ he]
      · rw [quotientTupleSum_eq_of_subset_eq _ R j _ _ _ _ he]
    _ = _ := signed_physical_support_orbital_integral B hc h W D SP l s R hR j f hf C hC

include l in
/-- The signed nonannular event occurring in the genuine WP disintegration
is precisely the full, summable catalogue of original `I_f(Y)` values. -/
theorem original_nonannular_signed_fibre_sum (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    Summable (originalCarrierSignedFibre B hc h SP R j f) ∧
    sourceSigned B hc h R j f = ∑' Y, originalCarrierSignedFibre B hc h SP R j f Y := by
  classical
  obtain ⟨W,D,s,hY,hFormula⟩ := exists_signed_physical_carrier_unfolding B hc h SP l
    WP.V5.Local.FrameHaar.fixedFrameHaarGeometry
  obtain ⟨hSum,he⟩ := hFormula R hR j f hf C hC
  have hSame (Y : CarrierImage B hc SP) :=
    (originalCarrierSignedFibre_eq_cover B hc h SP l Y (W Y) (D Y) (s Y) (hY Y)
      R hR j f hf C hC).symm
  refine ⟨hSum.congr hSame,?_⟩
  unfold sourceSigned
  simp only [nonannularEvent_eq_physical B hc h SP j hj]
  exact he.trans (tsum_congr hSame)

end Carrier

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (SB : SourceBundle A hc) (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)
  (AC : AmbientCurveCompatibility A T) (hInput : ExceptionalWaistContinuousInput T)

variable (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (j : ℕ) (f : BorelWindowTest R j)

/-- The original signed nonannular term in W.6, summed over the canonical
physical carrier images of the given WP surface. -/
def originalNonannularCarrierWindowSum (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  let B := A.model g n X
  let S := originalSupportingPieces B (hc g n X) (chosenSourceLift B.surface)
  ∑' Y : CarrierImage B (hc g n X) S,
    originalCarrierSignedFibre B (hc g n X) (SB.regularity g n hs X) S R j
      (extendWindowTest f.val) Y

/-- The original nonannular score with its actual support family displayed. -/
def nonannularCarrierWindowSumOnSupport (X : G.Moduli g n (fun _ => 0))
    (support : SupportingPieceClassics (A.model g n X) (hc g n X)) : ℝ :=
  let B := A.model g n X
  ∑' Y : CarrierImage B (hc g n X) support,
    originalCarrierSignedFibre B (hc g n X) (SB.regularity g n hs X) support R j
      (extendWindowTest f.val) Y

/-- The original simple-waist term in W.6, with each unoriented waist
counted once and both primitive generator signs inside its cyclic cover. -/
def originalWaistWindowSum (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  let B := A.model g n X
  ∑' γ : SimpleCurve B, hyperbolicSignedFibre (B.curves.length γ.val)
    (B.curves.representative γ.val).period_pos R j (extendWindowTest f.val)

set_option maxHeartbeats 6500000 in
-- The three actual frame and disintegration terms have large dependent types.
include MI AC hInput in
/-- Corrected W.3, including the actual per-surface W.6 and exact W.7/W.8
on the same original WP family. The common signed fibre family is selected
before the genus, tuple order, radius and bounded Borel test. -/
theorem actual_ordered_tuple_expansion_w3 :
    ∃ F : FibreFamily G,
      (∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
        F a b st L hL R hR j hj f ((Slices.typeSource a b st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup
              (W0.typeData a b st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
        (f : BorelWindowTest R j),
      (∀ X : G.Moduli g n (fun _ => 0),
        (∫ fr : FrameBundle (SB.group g n hs X),
          ∑ t : OrderedTuple (frameConfiguration (SB.group g n hs X) R fr).atoms j,
            f.val (orderedTupleInWindow (SB.group g n hs X) R fr j t)
          ∂frameMeasure (SB.group g n hs X)) =
          (n : ℝ) * WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val +
          originalWaistWindowSum A g n R j f X +
          originalNonannularCarrierWindowSum A hc SB g n hs R j f X) ∧
      (rootCap R j+2 < g →
        (∫ X, originalNonannularCarrierWindowSum A hc SB g n hs R j f X ∂wpProbability G g n) =
          literalFullFormula F g n R hR j hj f) ∧
      Integrable (originalWaistWindowSum A g n R j f) (wpProbability G g n) ∧
      (∫ X, originalWaistWindowSum A g n R j f X ∂wpProbability G g n) =
        ∑ o : T.Orbit g n 1, ((T.cut o).orientationStabilizerIndex : ℝ)⁻¹ *
          ∫ L in Icc 0 R, annularWeight R j f.val L * L *
            ((T.cut o).volumeProduct G (fun _ => L) / cuspVolume G g n) := by
  classical
  obtain ⟨F,hF,hMean⟩ := exists_original_probability_literal_W7 W0 Slices
  refine ⟨F,hF,?_⟩
  intro g n hs R hR j hj f
  obtain ⟨C,_,hC⟩ := f.property.2
  have hCabs (a : WindowTuple R j) : |f.val a| ≤ C := by simpa only [Real.norm_eq_abs] using hC a
  let Cp := max C 0
  have hExt (a : Fin j → PSL2) : |extendWindowTest f.val a| ≤ Cp := by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f.val Cp (le_max_right C 0)
      (fun z => (hC z).trans (le_max_left C 0)) a
  have he (X : G.Moduli g n (fun _ => 0)) :
      sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hs X) R j
          (extendWindowTest f.val) =
        originalNonannularCarrierWindowSum A hc SB g n hs R j f X :=
    (original_nonannular_signed_fibre_sum (A.model g n X) (hc g n X) (SB.regularity g n hs X) _
      (chosenSourceLift (A.model g n X).surface) R hR j hj _
      (measurable_extendWindowTest f.val f.property.1) Cp hExt).2
  refine ⟨?_,?_,?_⟩
  · intro X
    have h := WP.V5.FiniteMean.actual_three_term_frame_identity (A.model g n X) (hc g n X)
      (SB.regularity g n hs X) (chosenSourceLift (A.model g n X).surface)
      ((W0.typeData g n hs).sourceCusps X).peripheral R hR j hj f.val f.property.1 C hCabs
    rw [he X] at h
    exact h
  · intro hLarge
    simp_rw [← he]
    exact (hMean T g n hs R hR j hj hLarge f).1
  · exact actual_waist_wp_mean_w8_all_signatures A T MI AC hInput hs R j hj f

set_option maxHeartbeats 6500000 in
-- Identifying the displayed support family unfolds the dependent WP integrals.
include MI AC hInput in
/-- The W.3 expansion on the original carrier family constructed in the proof. -/
theorem actual_ordered_tuple_expansion_w3_with_support :
    ∃ (support : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)),
        SupportingPieceClassics (A.model g n X) (hc g n X)) (F : FibreFamily G),
      (∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
        F a b st L hL R hR j hj f ((Slices.typeSource a b st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup
              (W0.typeData a b st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
        (f : BorelWindowTest R j),
      (∀ X : G.Moduli g n (fun _ => 0),
        (∫ fr : FrameBundle (SB.group g n hs X),
          ∑ t : OrderedTuple (frameConfiguration (SB.group g n hs X) R fr).atoms j,
            f.val (orderedTupleInWindow (SB.group g n hs X) R fr j t)
          ∂frameMeasure (SB.group g n hs X)) =
          (n : ℝ) * WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val +
          originalWaistWindowSum A g n R j f X +
          nonannularCarrierWindowSumOnSupport A hc SB g n hs R j f X (support g n X)) ∧
      (rootCap R j+2 < g →
        (∫ X, nonannularCarrierWindowSumOnSupport A hc SB g n hs R j f X (support g n X)
            ∂wpProbability G g n) =
          literalFullFormula F g n R hR j hj f) ∧
      Integrable (originalWaistWindowSum A g n R j f) (wpProbability G g n) ∧
      (∫ X, originalWaistWindowSum A g n R j f X ∂wpProbability G g n) =
        ∑ o : T.Orbit g n 1, ((T.cut o).orientationStabilizerIndex : ℝ)⁻¹ *
          ∫ L in Icc 0 R, annularWeight R j f.val L * L *
            ((T.cut o).volumeProduct G (fun _ => L) / cuspVolume G g n) := by
  classical
  obtain ⟨F, hRep, hExpansion⟩ :=
    actual_ordered_tuple_expansion_w3 A hc SB W0 Slices T MI AC hInput
  exact ⟨(fun g n X => originalSupportingPieces (A.model g n X) (hc g n X)
    (chosenSourceLift (A.model g n X).surface)), F, hRep, hExpansion⟩

end WP.V5.Stage1.CyclicModels
