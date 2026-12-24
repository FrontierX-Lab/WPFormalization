import Papers.WP.Proof.Local.FiniteDensityLaw.OriginalW4
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.AreaRate
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Leading physical densities and the full one- and two-root error estimates. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Local.FiniteDensityLaw

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.ParabolicMean
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.NativeRootBudget
open WP.V5.OriginalLeadingPattern WP.V5.Local.AnnularVariance WP.V5.AnnularMean
open WP.V5.Stage1.PairKernelLimit WP.V5.Stage1.MixedCarrierWaist
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.SupportConjugation WP.V5.CarrierCut WP.V5.CarrierRootedCut
open WP.V5.OuterSigned

set_option maxHeartbeats 3200000 in
-- Instantiate the common fibre family in all carrier and annular estimates at once.
/-- The actual density estimates share one represented fibre family.
The constants precede the choice of bounded tests for both root counts. -/
theorem joint_density_and_two_carrier_bounds (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
  (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) :
    ∃ (F : FibreFamily (G₀))
      (SP : ∀ m (X : (G₀).Moduli (gs m) (ns m) (fun _ => 0)),
        SupportingPieceClassics ((A₀).model (gs m) (ns m) X) ((AC₀).complete_domain (gs m) (ns
          m) X))
      (boundary : ∀ m (X : (G₀).Moduli (gs m) (ns m) (fun _ => 0)),
        CarrierImage ((A₀).model (gs m) (ns m) X) ((AC₀).complete_domain (gs m) (ns m) X) (SP m
          X) →
          Finset ((A₀).model (gs m) (ns m) X).curves.Primitive),
      (∀ m (X : (G₀).Moduli (gs m) (ns m) (fun _ => 0))
        (Y : CarrierImage ((A₀).model (gs m) (ns m) X) ((AC₀).complete_domain (gs m) (ns m) X)
          (SP m X)),
        let B := (A₀).model (gs m) (ns m) X
        ∃ Q : IntrinsicPiece B, IntrinsicRegionData B Q ∧ IntrinsicBoundaryData B Q ∧
          Q.point '' intrinsicInterior Q.model = Y.val ∧ boundary m X Y = boundaryCatalogue B Q) ∧
      (∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (f : BorelWindowTest R j) (rho : MarkedRepresentation ((W₀).typeData a b
          st).referencePeripheral L),
        F a b st L hL R hR j hj f (((markedBoundarySource J₀).slices.typeSource a b
          st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup ((W₀).typeData a b
              st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      (∃ M : ℕ, ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (f : BorelWindowTest R j) (K : ℝ), 0 ≤ K → (∀ a, |f.val a| ≤ K) →
        Integrable (F a b st L hL R hR j hj f) ((G₀).wpMeasure a b L) ∧
        ∀ X, |F a b st L hL R hR j hj f X| ≤
          (M : ℝ)^j*K*(2*Real.pi*(2*(a : ℝ)+(b : ℝ)-2)+(∑ i, L i)*Real.sinh (R/2))) ∧
      (∀ (a k : ℕ) (hk : 0 < k) (st : WP.Stable 0 (a+k)) (R' : ℝ), 0 ≤ R' →
        TendstoUniformlyOn (fun m => finiteLeadingPlanarDensity (G₀) a k hk (gs m) (ns m))
          (limitLeadingPlanarDensity jointTheory (G₀) a k lam) atTop {L | ∀ i, L i ∈ Icc 0 R'} ∧
        ∀ m (f : BorelWindowTest R j),
          leadingPatternIntegral F (discretePattern k hk) (gs m) (ns m) 0 a st R hR j hj f /
            ((k.factorial : ℝ)*physicalArea (gs m) (ns m)) =
            ∫ L : PositiveLengths k,
              (sourceWPIntegral F 0 a k st L.val L.property R hR j hj f /
                (2*Real.pi^2)^WP.dimension 0 (a+k)) *
                finiteLeadingPlanarDensity (G₀) a k hk (gs m) (ns m) L.val
                  ∂positiveLengthMeasure) ∧
      (∀ m, 1 ≤ gs m → ∀ f : BorelWindowTest R j,
        leadingW7Contribution F (gs m) (ns m) R hR j hj f / physicalArea (gs m) (ns m) =
          ∑ k : Fin (rootCap R j+3), ∑ a : Fin (rootCap R j+3),
            if a.val+k.val ≤ rootCap R j+2 then
              if hk : 0 < k.val then
                if st : WP.Stable 0 (a.val+k.val) then
                  ∫ L : PositiveLengths k.val,
                    (sourceWPIntegral F 0 a.val k.val st L.val L.property R hR j hj f /
                      (2*Real.pi^2)^WP.dimension 0 (a.val+k.val)) *
                      finiteLeadingPlanarDensity (G₀) a.val k.val hk (gs m) (ns m) L.val
                        ∂positiveLengthMeasure
                else 0
              else 0
            else 0) ∧
      (TendstoUniformlyOn (fun m => finiteLeadingWaistDensity jointTheory (gs m) (ns m))
        (limitLeadingWaistDensity jointTheory (G₀) lam) atTop (Icc 0 R) ∧
        (∀ m, 2 ≤ gs m → ∀ f : ℝ → ℝ, Measurable f → (∀ t ∈ Icc 0 R, |f t| ≤ 1) →
          (∫ X, planarSum (H₀) X R f ∂wpProbability (G₀) (gs m) (ns m)) /
            physicalArea (gs m) (ns m) =
          ∫ t in Icc 0 R, f t * finiteLeadingWaistDensity jointTheory (gs m) (ns m) t) ∧
        (∀ m, 3 ≤ gs m → ∀ f : ℝ → ℝ, Measurable f → (∀ t ∈ Icc 0 R, |f t| ≤ 1) →
          (∫ X, originalPlanarWaistSum (A₀) (AC₀).complete_domain (W₀) (hs m) R f X /
            (((A₀).model (gs m) (ns m) X).surface.area univ).toReal ∂wpProbability (G₀) (gs m)
              (ns m)) =
          ∫ t in Icc 0 R, f t * finiteLeadingWaistDensity jointTheory (gs m) (ns m) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ R →
          sSup (range (fun m => ∫ t in Icc 0 d, finiteLeadingWaistDensity jointTheory (gs m) (ns
            m) t)) +
            (∫ t in Icc 0 d, limitLeadingWaistDensity jointTheory (G₀) lam t) ≤ C*d^2) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop,
        ∀ (f q : BorelWindowTest R j) (K J : ℝ),
          0 ≤ K → 0 ≤ J → (∀ x, |f.val x| ≤ K) → (∀ x, |q.val x| ≤ J) →
          let g := gs m
          let n := ns m
          let μ := wpProbability (G₀) g n
          let XType := (G₀).Moduli g n (fun _ => 0)
          let w := annularWeight R j f.val
          let oneLoop := actualWaistClassSum (A₀) (AC₀).complete_domain (W₀) (hs m) (fun D =>
            D.components = 1) R w
          let splitGenus := actualWaistClassSum (A₀) (AC₀).complete_domain (W₀) (hs m)
            (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) R w
          let NN := originalNonleadingDisjointSignedSum (W₀) (hs m) R R j j f q
          let U := fun x : Fin 2 → ℝ => ENNReal.ofReal
            ((Iic R).indicator (fun L => |annularWeight R j f.val L|) (x 0) *
             (Iic R).indicator (fun L => |annularWeight R j q.val L|) (x 1))
          let AA := originalNonleadingWaistPairSum (A₀) (AC₀).complete_domain (W₀) (hs m) R U
          let fN := fun a => ENNReal.ofReal |extendWindowTest f.val a|
          let qN := fun L => ENNReal.ofReal |annularWeight R j q.val L|
          let Mlead := ∫⁻ X : XType,
            physicalMixedLeadingExteriorSumAtBoundary ((A₀).model g n X) ((AC₀).complete_domain
              g n X)
              ((B₀).regularity g n (hs m) X) (chosenWPLift (W₀) g n (hs m) X)
              (sourceCuspEquivAtWPLift (W₀) g n (hs m) X) (SP m X) (boundary m X) R R j fN qN ∂μ
          let Mfull := ∫⁻ X : XType, sourceNN ((A₀).model g n X) ((AC₀).complete_domain g n X)
            ((B₀).regularity g n (hs m) X) R j fN * actualSimpleSum ((A₀).model g n X) R qN ∂μ
          (∫ X : XType, sourceSigned ((A₀).model g n X) ((AC₀).complete_domain g n X)
            ((B₀).regularity g n (hs m) X)
              R j (extendWindowTest f.val) ∂μ) =
            leadingW7Contribution F g n R hR j hj f + nonleadingW7Contribution F g n R hR j hj f ∧
          |nonleadingW7Contribution F g n R hR j hj f| ≤ C*K ∧
          (∀ X : XType, actualSimpleSum ((A₀).model g n X) R w =
            originalPlanarWaistSum (A₀) (AC₀).complete_domain (W₀) (hs m) R w X + oneLoop X +
              splitGenus X) ∧
          Integrable oneLoop μ ∧ Integrable splitGenus μ ∧
          (∫ X, |oneLoop X| ∂μ) ≤ C*K ∧
          (∫ X, |splitGenus X| ∂μ) ≤ C*K/(g : ℝ) ∧
          Integrable NN μ ∧ (∫ X, |NN X| ∂μ) ≤ C*(g : ℝ)*K*J ∧
          Measurable AA ∧ (∫⁻ X, AA X ∂μ) ≤ ENNReal.ofReal (C*K*J*(g : ℝ)) ∧
          Mlead ≤ Mfull ∧ Mfull ≤ Mlead + ENNReal.ofReal (C*K*J*(g : ℝ)) :=
  original_wp_density_and_nonleading_w4 A₀ (AC₀).complete_domain T₀ μ₀ W₀
    (markedBoundarySource J₀).slices gs ns hs hg lam hlam hd R hR j hj

end WP.V5.Local.FiniteDensityLaw
