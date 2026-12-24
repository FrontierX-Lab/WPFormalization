import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Local.BallBorel.WholeBorel
import Papers.WP.Proof.Local.BallBorel.NativePrimitiveBound
import Papers.WP.Proof.Local.JointAreaSource.Whole
import Papers.WP.Proof.Local.CarrierNormalizer.Source
import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.OriginalWindow
import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.PhysicalBounds
import Papers.WP.Proof.Local.PositiveTupleExpansion.SameSourceAllRadius
import Papers.WP.Proof.Local.PositiveTupleExpansion.OriginalW3
import Papers.WP.Proof.Local.SourceRootFunctional.Actual
import Papers.WP.Proof.Local.FiniteDensityLaw.W9
import Papers.WP.Proof.Local.FiniteDensityLaw.W10
import Papers.WP.Proof.Local.FiniteDensityLaw.Unimodularity
import Papers.WP.Proof.Local.ParameterWindowLaw.OriginalW6

/-! Appendix W on the common WP source and its actual quotient geometry. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.V5
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.NativeQuotient WP.V5.Local.Statements

open WP.HigherOrder WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting
local notation "P₀" =>
  actualPsiTheory (actual_boundary_from_three.mpr Sparse.Cubic.geometric_higher)
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "hc₀" => actual_wp_ambient_complete_of_cohomological_comparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "S₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "MI₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
local notation "C₀" => quotientClassicalGeometry

/-- The ball decoder uses the quotient metric, area and root on the native surface. -/
theorem actual_joint_rooted_ball_extension : BallBorel.RootedBallBorelTarget C₀ :=
  BallBorel.rootedBallBorelTarget C₀

section
open WP.V5.Stage1.JointAreaSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEvent WP.V5.Local.CyclicSupport WP.V5.Local.CutTree
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCut WP.V5.Local.TupleAnnular
open WP.V5.Local.SupportCosets WP.V5.Local.CarrierPartition WP.V5.Local.SupportConjugation
open WP.V5.Stage1.FinitePrimitive
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.SignedRecords WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive

/-- The support theorem uses the lift of the given labelled surface. -/
theorem actual_joint_rooted_word_support (g n : ℕ) (hs : Stable g n)
    (X : (G₀).Moduli g n (fun _ => 0)) (j : ℕ) (hj : 1 ≤ j) (R : ℝ)
    (a : Fin j → PSL2) :
    let B := (A₀).model g n X
    let h := (B₀).regularity g n hs X
    (∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i)) →
      Function.Injective a → (∀ i, displacement (a i) ≤ R) →
      FullSourceW2 B (hc₀ g n X) h j R a :=
  full_source_short_based_words ((A₀).model g n X) (hc₀ g n X)
    ((B₀).regularity g n hs X) (chosenWPLift W₀ g n hs X) j hj R a

end

section
open WP.V5.SignedRecords
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.CutFullSupport
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.CarrierIntegrability WP.V5.Local.FixedTuple
open WP.V5.Local.SupportConjugation WP.V5.Local.CarrierPartition
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive WP.V5.RawFibre
open WP.V5.BoundedCodes WP.V5.ActualSignedFibre

/-- The signed carrier integral on the physical frames of each WP surface. -/
theorem actual_joint_rooted_carrier_unfolding (g n : ℕ) (hs : WP.Stable g n)
    (X : (G₀).Moduli g n (fun _ => 0)) (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (f : BorelWindowTest R j) :
    let B := (A₀).model g n X
    let c := hc₀ g n X
    let h := (B₀).regularity g n hs X
    let l := chosenWPLift W₀ g n hs X
    let beta := sourceCuspEquivAtWPLift W₀ g n hs X
    ∃ SP : SupportingPieceClassics B c,
    ∃ q : ∀ _Y : CarrierImage B c SP, StarRecord B c l beta,
      (∀ Y, let Q := recordPiece B c l (q Y).catalogue (q Y).simple (q Y).disjoint beta (q Y).root
        Q.point '' intrinsicInterior Q.model = Y.val) ∧
      let fibre (Y : CarrierImage B c SP) :=
        signedFibre (starGroup B c l beta h (q Y)) R j (extendWindowTest f.val)
      Summable fibre ∧
        (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j
          (nonannularPrimitiveTupleSubset B c h SP j)
          (nonannularPrimitiveTupleSubset_invariant B c h SP j) (extendWindowTest f.val) fr
            ∂frameMeasure (sourceGroup B.surface h)) =
          ∑' Y : CarrierImage B c SP, fibre Y :=
  original_source_window_carrier_unfolding_w2_with_carrier_records W₀ g n hs X R hR j hj f

end

section
open WP.V5.SignedRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.SupportConjugation WP.V5.Local.CoreMarking
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.ActualCutFibre
open WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Local.PositiveEnvelope
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.TupleIntegral WP.V5.ActualSignedFibre WP.V5.Spectral
open WP.V5.SignedWP

/-- The integrated envelope on these very same bordered WP fibres. -/
theorem actual_joint_rooted_fibre_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ (h a k : ℕ) (hs : WP.Stable h (a+k)) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
      (j : ℕ) (_hj : 0 < j) (f : WindowTuple R j → ℝ) (_hf : Measurable f)
      (K : ℝ) (_hK : 0 ≤ K) (_hTest : ∀ t, |f t| ≤ K),
      Integrable (sameGSignedFibre ((W₀).typeData h (a+k) hs) ((S₀).typeSource h (a+k) hs)
        (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx) R j (extendWindowTest f))
        ((G₀).wpMeasure h (a+k) (carrierBoundaryLengths a x)) ∧
      |signedWPIntegral (W₀) (S₀) h a k hs x hx R j f| ≤
        (M : ℝ)^j*K*(2*Real.pi*(2*(h:ℝ)+(a:ℝ)+(k:ℝ)-2)+
          (∑ i : Fin k, x i)*Real.sinh (R/2))*
        wpVolume (G₀) h (a+k) (carrierBoundaryLengths a x) :=
  uniform_fixed_type_wp_fibre_w3 W₀ S₀ R hR

end

section
open WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof WP.V5.Local.BasedCarrier
open WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral WP.V5.Local.CarrierIntegrability
open WP.V5.Local.CarrierPartition WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.SupportConjugation WP.V5.Local.FilledComponent WP.V5.Local.FN
open WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CyclicUnfold
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift WP.External
open WP.V5.SignedRecords WP.V5.Stage1.FinitePrimitive

/-- All three summands on one supporting family for every displacement radius. -/
theorem actual_joint_rooted_tuple_expansion (g n : ℕ) (hst : WP.Stable g n)
    (X : (G₀).Moduli g n (fun _ => 0)) :
    let B:=(A₀).model g n X
    let hc:=hc₀ g n X
    let h:=(B₀).regularity g n hst X
    let SP := originalSupportingPieces B hc (chosenSourceLift B.surface)
    ∃ (W : CarrierImage B hc SP→Finset PSL2)
      (D : ∀ Y : CarrierImage B hc SP,WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP,SupportCluster B hc h (W Y) (D Y)),
      (∀ Y,Y.val=filledInterior B hc h (W Y) (D Y) SP (s Y)) ∧
      ∀ R : ℝ,∀ j : ℕ,0<j→∀ f : WindowTuple R j→ℝ,Measurable f→
      ∀ C : ℝ,(∀ a,|f a|≤C)→
      Summable (fun gamma : SimpleCurve B=>hyperbolicSignedFibre (B.curves.length gamma.val)
        (B.curves.representative gamma.val).period_pos R j (extendWindowTest f)) ∧
      Summable (fun Y=>carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j (extendWindowTest f)) ∧
      (∫ fr : FrameBundle (sourceGroup B.surface h),
        ∑ t : OrderedTuple (frameConfiguration (sourceGroup B.surface h) R fr).atoms j,
          f (orderedTupleInWindow (sourceGroup B.surface h) R fr j t)
        ∂frameMeasure (sourceGroup B.surface h))=
      (n:ℝ)*parabolicSignedFibre R j (extendWindowTest f)+
      (∑' gamma : SimpleCurve B,hyperbolicSignedFibre (B.curves.length gamma.val)
        (B.curves.representative gamma.val).period_pos R j (extendWindowTest f))+
      ∑' Y,carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j (extendWindowTest f) :=
  same_source_all_radius_exact_tuple_expansion B₀ W₀ g n hst X
    (originalSupportingPieces ((A₀).model g n X) (hc₀ g n X)
      (chosenSourceLift ((A₀).model g n X).surface))

end

section
open WP.V5.RootFunctional
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.NativeRootBudget WP.V5.ExteriorSource
open WP.V5.SourceUnbox

set_option maxHeartbeats 3000000 in
-- The dependent marked slices and the ordered carrier source use one WP geometry.
/-- The ordered slot formula on the original moduli probability with canonical slices. -/
theorem actual_joint_rooted_carrier_mean :
 ∃F:FibreFamily (G₀),
   (∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
     (rho:MarkedRepresentation ((W₀).typeData a b st).referencePeripheral L),
     F a b st L hL R hR j hj f
       (((S₀).typeSource a b st).toOriginal L hL (toModuli rho))=
       WP.V5.ActualSignedFibre.signedFibre
         (WP.V5.ActualCutFibres.representedCoreGroup
           ((W₀).typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
   ∀(g n:ℕ)(hg:WP.Stable g n)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(_hLarge:rootCap R j+2<g)(f:BorelWindowTest R j),
     ((∫X,WP.V5.OuterSigned.sourceSigned ((A₀).model g n X) (hc₀ g n X)
       ((B₀).regularity g n hg X) R j (extendWindowTest f.val) ∂wpProbability (G₀) g n)=
       literalFullFormula F g n R hR j hj f) ∧
     (∀(k:ℕ)(p:SlotPattern k)(h0 a:ℕ)(hr:WP.Stable h0 (a+k)),
       2*h0+a+k≤rootCap R j+2→∀E:ExteriorAllocation p g n h0 a,
         Integrable (fun y =>
           WP.V5.SourceLabels.exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f)
           positiveLengthMeasure) ∧
     ∀(k:ℕ)(p:FullSlotPattern k)(h0 a:ℕ),
       2*h0+a+k≤rootCap R j+2→p.blocks=∅→
       ∀gen cusps:{b//b∈p.blocks}→ℕ,¬p.Admissible g n h0 a gen cusps := by
    obtain ⟨F, hf, he⟩ := exists_original_probability_literal_W7 W₀ S₀
    exact ⟨F, hf, he T₀⟩

end

section
open WP.V5.Local.FiniteDensityLaw
open WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Local WP.V5.RawFibre WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.Local.BorderedSource
open WP.V5.OriginalLeadingPattern WP.V5.PlanarLimit WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedLeading WP.V5.Stage1.LeadingLimit
open WP.V5.Local.ParabolicMean WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.ExteriorSource WP.V5.RootFunctional
open WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.LeadingCandidates

/-- The planar leading density converges uniformly on the full closed box. -/
theorem actual_joint_rooted_planar_density
    (a k : ℕ) (hk : 0 < k) (st : WP.Stable 0 (a + k))
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun m => finiteLeadingPlanarDensity G₀ a k hk (gs m) (ns m))
      (limitLeadingPlanarDensity P₀ G₀ a k lam) atTop {L | ∀ i, L i ∈ Icc 0 R} :=
  actual_leading_planar_density_w9 _ G₀ a k hk st gs ns hs hg lam hlam hd R hR

end

section
open WP.V5.Local.FiniteDensityLaw
open WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Local.ParabolicMean WP.V5.FiniteMean
open WP.V5.Stage1.PositivePlanar.Weighted

/-- The planar waist density and its uniform short-interval bound. -/
theorem actual_joint_rooted_waist_density (gs ns : ℕ → ℕ)
    (hs : ∀ k, WP.Stable (gs k) (ns k)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    (∀ k, 2 ≤ gs k → ∀ f : ℝ → ℝ, Measurable f →
        (∀ t ∈ Icc 0 R, |f t| ≤ 1) →
        (∫ X : (G₀).Moduli (gs k) (ns k) (fun _ => 0), planarSum H₀ X R f
          ∂wpProbability (G₀) (gs k) (ns k)) / physicalArea (gs k) (ns k) =
          ∫ t in Icc 0 R, f t * finiteLeadingWaistDensity P₀ (gs k) (ns k) t) ∧
    TendstoUniformlyOn (fun k => finiteLeadingWaistDensity P₀ (gs k) (ns k))
      (limitLeadingWaistDensity P₀ (G₀) lam) atTop (Icc 0 R) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ R →
      sSup (range (fun k => ∫ t in Icc 0 d, finiteLeadingWaistDensity P₀ (gs k) (ns k) t)) +
        (∫ t in Icc 0 d, limitLeadingWaistDensity P₀ (G₀) lam t) ≤ C*d^2 := by
    obtain ⟨h, he⟩ := actual_leading_waist_density_w10 _ G₀ gs ns hs hg lam hlam hd R hR
    exact ⟨h H₀ T₀ MI₀, he⟩

end

section
open WP.V5.Local.ParameterLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.Local.Factorial.TVProof
open WP.V5.Local.HyperbolicLaw WP.V5.MeasuredGeometry WP.V5.Local.SamplingFamily
open WP.V5.Local.Factorial.ZeroOrder
open WP.V5.Local.DoubleSurface WP.V5.Local.MarkedQuotientMTP

set_option maxHeartbeats 3000000 in
-- Unify the finite-density and parameterized families with the actual quotient model.
/-- A single unimodular limiting family, continuous windows and the plane endpoint. -/
theorem actual_joint_rooted_limiting_family :
    ∃ η : PositiveDensity → Measure SurfaceGroup,
      (∀ p, IsSurfaceIRS (η p) ∧
        IsUnimodularHyperbolicLaw C₀ (unframedQuotientLaw C₀ (η p)) ∧
        AnnealedAt B₀ C₀ p.val (unframedQuotientLaw C₀ (η p))) ∧
      (∀ p₀ (R : ℝ), 0 ≤ R → ∀ j : ℕ, Tendsto (fun p : PositiveDensity => totalVariationDistance
        (expectedFactorialMeasure ((η p).map (fun Γ => primitiveConfigurationExact Γ R)) j)
        (expectedFactorialMeasure ((η p₀).map (fun Γ => primitiveConfigurationExact Γ R)) j))
          (𝓝 p₀) (𝓝 0)) ∧
      (∀ p₀ (r : ℝ≥0), Tendsto (fun p : PositiveDensity => totalVariationDistance
        (ballLaw C₀ (unframedQuotientLaw C₀ (η p)) r)
        (ballLaw C₀ (unframedQuotientLaw C₀ (η p₀)) r)) (𝓝 p₀) (𝓝 0)) ∧
      ∀ r : ℝ≥0, Tendsto (fun p : PositiveDensity => totalVariationDistance
        (ballLaw C₀ (unframedQuotientLaw C₀ (η p)) r)
        (Measure.dirac (compactBallGHP actualH2Pointed r))) planeParameterFilter (𝓝 0) := by
    obtain ⟨η, h, hrest⟩ := original_w6_actual_density_factorial_and_ball_tv
      B₀ W₀ S₀ T₀ MI₀ C₀
    exact ⟨η, fun p => ⟨(h p).1, actual_surfaceIRS_unframed_unimodular C₀ (η p) (h p).1,
      (h p).2⟩, hrest⟩

end

section
open WP.V5.Stage1.CarrierNormalizer
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.TupleAnnular WP.V5.Local.TupleIntegral
open WP.V5.Local.CosetUnfolding WP.V5.Local.PhysicalReindex
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets WP.V5.Local.PhysicalCosets
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.SignedRecords WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive

/-- Root closure and uniqueness of the carrier coset for the actual supporting pieces. -/
theorem actual_joint_rooted_carrier_algebra (g n : ℕ) (hs : Stable g n)
    (X : (G₀).Moduli g n (fun _ => 0)) :
    let B := (A₀).model g n X
    let hc := hc₀ g n X
    let h := (B₀).regularity g n hs X
    let l := chosenWPLift W₀ g n hs X
    let P := originalSupportingPieces B hc l
    ∀ (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
      (s : SupportCluster B hc h W D),
    (∀ (z : ℍ), z ∈ liftedInterior B hc h W D P s →
      (∀ (b : Deck (sourceGroup B.surface h)) (m : ℕ), 0 < m →
        b^m ∈ liftedSupportStabilizer B hc h W D P s z →
        b ∈ liftedSupportStabilizer B hc h W D P s z) ∧
      (∀ b : liftedSupportStabilizer B hc h W D P s z,
        RootClosed.Primitive b ↔ IsPrimitiveIn (sourceGroup B.surface h).val.group
          ((b : Deck (sourceGroup B.surface h)) : PSL2)) ∧
      Subgroup.normalizer (liftedSupportStabilizer B hc h W D P s z) =
        liftedSupportStabilizer B hc h W D P s z) ∧
    (∀ (j : ℕ), 1 ≤ j → ∀ (a : PrimitiveDeckTuple (sourceGroup B.surface h) j),
      a ∈ ambientPhysicalTupleSubset B hc h P (filledInterior B hc h W D P s) j →
      ∃! q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D P s,
        ∀ i, (q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2) ∈
          subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) :=
  fun W D s => full_source_carrier_algebra ((A₀).model g n X) (hc₀ g n X)
    ((B₀).regularity g n hs X) W D _ (chosenWPLift W₀ g n hs X) s

end

section
open WP.V5.SignedRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.SupportConjugation WP.V5.Local.CoreMarking
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.ActualCutFibre
open WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Local.PositiveEnvelope
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.TupleIntegral WP.V5.ActualSignedFibre WP.V5.Spectral

open WP.V5.Stage1.FinitePrimitive WP.V5.Local.CarrierIntegrability WP.V5.Local.FixedTuple
open WP.V5.Local.CarrierPartition WP.V5.RawFibre

/-- The same measured surface supplies the full-support envelope and both physical slots. -/
theorem actual_joint_rooted_physical_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ (g n : ℕ) (hs : Stable g n) (X : (G₀).Moduli g n (fun _ => 0)),
      let B := (A₀).model g n X
      let hc := hc₀ g n X
      let h := (B₀).regularity g n hs X
      let l := chosenWPLift W₀ g n hs X
      let beta := sourceCuspEquivAtWPLift W₀ g n hs X
      let SP := originalSupportingPieces B hc l
      ∀ Y : CarrierImage B hc SP,
      ∃ q : StarRecord B hc l beta,
      let Q := recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      Q.point '' intrinsicInterior Q.model = Y.val ∧
      ∀ (j : ℕ) (_hj : 0 < j) (f : WindowTuple R j → ℝ) (_hf : Measurable f)
        (K : ℝ) (_hK : 0 ≤ K) (_ht : ∀ a, |f a| ≤ K),
        |physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f) Y| ≤
          (M : ℝ)^j*K*((B.surface.area Y.val).toReal+
            boundaryLength Q.boundary*Real.sinh (R/2)) :=
  by
    obtain ⟨M, hM⟩ := uniform_physical_rooted_fibre_w3_with_carrier_record.{0,0} R hR
    exact ⟨M, fun g n hs X Y => hM ((A₀).model g n X) (hc₀ g n X)
      ((B₀).regularity g n hs X) (chosenWPLift W₀ g n hs X) n
      (sourceCuspEquivAtWPLift W₀ g n hs X) _ Y⟩

end

end WP.V5.GenuineChildCut
