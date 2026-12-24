import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.ClassifiedStableMassLower
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.MarkedPointMass
import Papers.WP.Proof.Coefficients.V5StableGenusGamma.ActualValue
import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.CoefficientTransfer
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.LeadingDense
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.SignedDense
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.LeadingCapMass
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedSourceEnvelope
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedSourceEnvelopeIntegral
import Papers.WP.Proof.Local.TwoRootKernelFold.OrderedCoefficientIntegral
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Marked coefficient transfer and signed pair limits at the diverging density endpoint. -/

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

namespace WP.V5.Stage1.CuspEndpoint

open scoped _root_.Topology ENNReal BigOperators
open Set
open Filter
open WP.Analysis
open WP.RandomGeometry
open WP.External
open WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.StableGenusGamma
open WP.V5.DenseGeometry
open EndpointRoot
open SignedParentShift
open WP.TightSeparating
open WP.V5.Stage1.StableEnvelope
open MeasureTheory
open WP
open WP.External.HyperbolicPacking
open WP.V5.Spectral
open WP.V5.Local
open WP.V5.Local.Joint
open WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.NSSecond
open WP.V5.DenseNonsimpleL1
open WP.V5.HuangLinearity
open WP.V5.DenseOverlap
open WP.V5.Stage1.NonsimpleFunctional
open WP.V5.Stage1.OrbitalEndpoint
open WP.V5.CoefficientsVolume
open CapRoot
open CapFunctional
open GraphCoefficient
open WP.Critical
open WP.V5.Local.TupleIntegral
open WP.V5.RawFibre
open WP.V5.Local.Representation
open WP.V5.Local.BorderedWP
open WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.PairTypedSigned
open WP.V5.Stage1.PairTypedOuter
open WP.V5.Stage1.PairSigned
open WP.V5.Stage1.PairSignedKernel
open WP.V5.Stage1.RootedGenus
open WP.V5.ActualSignedFibre
open WP.V5.ActualCutFibres
open WP.V5.Stage1.SkeletonSeries
open WP.Task2.CoefficientsWindows
open WP.V5.Local.SphereFamily
open WP.V5.Stage1.PairKernelLimit
open WP.V5.DenseTwoCarrier
open WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.PairHistogram
open WP.V5.Stage1.ProfilePower
open WP.V5.RootRegularity
open WP.V5.Stage1.PairKernelFold
open WP.V5.AHPairWindows

set_option maxHeartbeats 4200000 in
-- The complete boundary series and the physical source are reduced at the same indices.
/-- The two-sided mass estimate keeps the same scale on every length box. -/
theorem joint_classified_endpoint_mass (b w d a : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ) (hw : 1 ≤ w)
    (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2) (hp : ∀ i, 1 ≤ p i)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun m => (ns m:ℝ) / (gs m:ℝ)) atTop atTop →
      ∀ᶠ m in atTop,
      ∀ (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i t, Lc i t ∈ Icc (0:ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0:ℝ) L₀) →
        let x := primitiveSaddleX (gs m) (ns m)
        let Q := classifiedGraphSeries jointTheory (G₀) b w (gs m-d) q p Lc Ls
        let V := classifiedGraphValue jointTheory (G₀) b w (gs m-d) q p Lc Ls x
        let s := (1-x/xCritical)/Real.sqrt (gs m)
        let mass := PowerSeries.coeff (ns m-a) Q * x^(ns m-a) / V
        c*s ≤ mass ∧ mass ≤ C*s :=
  classified_endpoint_point_mass_two_sided jointTheory (G₀) b w d a q p hw hq hq2 hp L₀ hL₀

set_option maxHeartbeats 4200000 in
-- The complete boundary series and the physical source are reduced at the same indices.
/-- The marked parent ratio treats both marks. -/
theorem joint_marked_parent_ratio (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (c a : ℕ) (hc : c = 1 ∨ c = 2) :
    let x := fun j => primitiveSaddleX (gs j) (ns j)
    Tendsto (fun j => cuspMass jointTheory (gs j) c (ns j-a) (x j) /
      cuspMass jointTheory (gs j) 1 (ns j-1) (x j)) atTop (𝓝 1) :=
  actual_marked_parent_mass_ratio_endpoint jointTheory gs ns hg hd c a hc

set_option maxHeartbeats 4200000 in
-- The complete boundary series and the physical source are reduced at the same indices.
/-- The gamma convolution keeps the genus and stable degree factors. -/
theorem joint_stable_gamma :
    ∃ C : ℝ, 0 < C ∧ ∀ (w N : ℕ) (p : Fin w → ℕ), (∀ i, 1 ≤ p i) →
      ∀ x ∈ Ico (0 : ℝ) xCritical,
      Real.sqrt (totalComplexity w N p : ℝ) * stableGenusValue jointTheory w N p x ≤
        (C^w * (4 : ℝ)⁻¹^N * (Z (inverseY x))⁻¹^(totalComplexity w N p) *
          Real.rpow (r (inverseY x)) (((∑ i, p i : ℕ) : ℝ)/2)) *
            (Real.sqrt (w : ℝ) * (3 : ℝ)^w * ((totalComplexity w N p - w).factorial : ℝ)) :=
  actual_stable_genus_gamma_bound jointTheory

set_option maxHeartbeats 4200000 in
-- The complete boundary series and the physical source are reduced at the same indices.
/-- Coefficient transfer with the marked parent in the denominator. -/
theorem joint_classified_parent_transfer (b w : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hp : ∀ i, 1 ≤ p i) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ (g d a₀ n : ℕ) (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
      (∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) →
      2*d+(b+w)+16 ≤ g → a₀ ≤ n → M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      let x := primitiveSaddleX g n
      x ∈ Ioo (0 : ℝ) xCritical ∧
        PowerSeries.coeff (n-a₀) (classifiedGraphSeries jointTheory (G₀) b w (g-d) q p Lc Ls) /
          realCoeff (iteratedDeriv 1 (Phi jointTheory g)) (n-1) ≤
            C * x^((a₀ : ℤ)-1) * (classifiedGraphValue jointTheory (G₀) b w (g-d) q p Lc Ls x /
              markedF jointTheory g 1 x) :=
  classified_parent_coefficient_transfer jointTheory (G₀) b w q p hq hp L₀ hL₀

set_option maxHeartbeats 4200000 in
-- The complete boundary series and the physical source are reduced at the same indices.
/-- The leading term and its error on the physical signed test pair. -/
theorem joint_dense_leading_pair (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    let L := fun i => signedHuangDisjointCutStratumExpectation (markedBoundaryFamily J₀) (T₀)
      true (gs i) (ns i) f q T
    let J := fun i => ∫ X, disjointTracePairSum ((A₀).model (gs i) (ns i) X) f q T
      ∂wpProbability (G₀) (gs i) (ns i)
    Tendsto (fun i => L i/(ns i:ℝ)^2) atTop
        (𝓝 (criticalNonsimpleFunctional (markedBoundaryFamily J₀) f
          T*criticalNonsimpleFunctional (markedBoundaryFamily J₀) q T)) ∧
      Tendsto (fun i => (J i-L i) / (ns i:ℝ)^2) atTop (𝓝 0) :=
  original_dense_signed_leading_cut_expectation A₀ (AC₀).complete_domain W₀
    (markedBoundarySource J₀).slices
    (markedBoundaryFamily J₀) (markedBoundarySource J₀).native T₀
    gs ns hg hd f q T B C hf hq

set_option maxHeartbeats 4200000 in
-- The complete boundary series and the physical source are reduced at the same indices.
/-- The full signed disjoint expectation on the same source. -/
theorem joint_dense_disjoint_pair (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    (∀ᶠ i in atTop,
      (∫ X, disjointTracePairSum ((A₀).model (gs i) (ns i) X) f q T
         ∂wpProbability (G₀) (gs i) (ns i)) =
        originalHuangSignedDisjointCutExpectation (markedBoundaryFamily J₀) (T₀) (gs i) (ns i) f
          q T) ∧
    Tendsto (fun i => originalHuangSignedDisjointCutExpectation (markedBoundaryFamily J₀) (T₀)
      (gs i) (ns i) f q T /
      (ns i : ℝ)^2) atTop
      (𝓝 (criticalNonsimpleFunctional (markedBoundaryFamily J₀) f T*criticalNonsimpleFunctional
        (markedBoundaryFamily J₀) q T)) :=
  original_dense_signed_disjoint_cut_expectation A₀ (AC₀).complete_domain W₀
    (markedBoundarySource J₀).slices
    (markedBoundaryFamily J₀) (markedBoundarySource J₀).native T₀
    gs ns hg hd f q T B C hf hq

set_option maxHeartbeats 4200000 in
-- The complete boundary series and the physical source are reduced at the same indices.
/-- The leading cap root mass is asymptotic to the parent mass. -/
theorem joint_leading_cap_ratio (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, L i t ∈ Icc (0 : ℝ) L₀) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (a c : ℕ) (hc : c = 1 ∨ c = 2) :
    Tendsto (fun j => leadingCapRootMass jointTheory (G₀) b p L (gs j) (ns j) a c /
      cuspMass jointTheory (gs j) 1 (ns j-1) (primitiveSaddleX (gs j) (ns j))) atTop (𝓝 1) :=
  actual_leading_cap_mass_ratio_endpoint jointTheory (G₀) b p hp hp2 L₀ hL₀ L hL gs ns hg hd a c
    hc

set_option maxHeartbeats 4200000 in
-- The complete boundary series and the physical source are reduced at the same indices.
/-- The second mark moves the scaled center by a negligible amount. -/
theorem joint_second_mark_shift (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop) :
    let x := fun j => primitiveSaddleX (gs j) (ns j)
    let σ := fun j => Real.sqrt ((complexity (gs j) 1:ℝ)*euler Psi (x j))
    Tendsto (fun j => ((complexity (gs j) 2:ℝ)*Psi (x j) -
      (complexity (gs j) 1:ℝ)*Psi (x j)) / σ j) atTop (𝓝 0) :=
  actual_second_mark_model_shift_negligible gs ns hg hd

set_option maxHeartbeats 4200000 in
-- The complete boundary series and the physical source are reduced at the same indices.
/-- One represented family supplies the pointwise and integrated profile envelopes. -/
theorem joint_signed_source_envelopes :
    ∃ F : FibreFamily (G₀),
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation ((W₀).typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f (((markedBoundarySource J₀).slices.typeSource g n
          st).toOriginal L hL (toModuli rho)) =
          signedFibre (representedCoreGroup ((W₀).typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      (∀ {k1 k2 u₀ v₀ w₀ : ℕ}
        (p : SlotPattern (k1+k2))
        (_hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
        (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
        (_st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
        (_st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
        (L₀ : ℝ) (_hL₀ : 0 ≤ L₀)
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k)
        (e : Fin (Finset.univ \
          ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex
            p)+1)))).card ≃
            Fin (u₀+v₀+w₀))
        (_hCaps : capDegreesOf (twoRootSkeleton p (Equiv.refl _))
          {selectedRoots p 0,selectedRoots p 1} e = capDegrees u₀ v₀),
        let T := twoRootSkeleton p (Equiv.refl _)
        let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
        let gDist := ∑ i ∈ U, h i
        let kSlots := carrierSlots T.emptyCuspData U
        let seams := (T.emptyCuspData.internalEdges U).card
        ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
          ∀ (g n : ℕ), graphGenusThreshold gDist kSlots seams u₀ v₀ w₀ U.card ≤ g →
            (∑ i ∈ U,d i) ≤ n → M ≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ) →
            ∀ x : PositiveLengths (Fintype.card p.Edge), (∀ i,x.val i ∈ Icc (0 : ℝ) L₀) →
              let s := primitiveSaddleX g n
              s ∈ Ioo (0 : ℝ) xCritical ∧
              |(∑' a : ExteriorInner n p,
                if outsideGenus U a.1 ∈ actualProfileAllocations T U e
                  (g-genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h) then
                  printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
                    R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x
                else 0)| ≤ C*(n:ℝ)*s^((((∑ i ∈ U,d i):ℕ):ℤ)-1) *
                  patternScale gDist kSlots seams u₀ v₀ w₀ U.card g s) ∧
      (∀ {k1 k2 u₀ v₀ w₀ : ℕ}
        (p : SlotPattern (k1+k2))
        (_hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
        (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
        (_st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
        (_st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k)
        (e : Fin (Finset.univ \
          ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex
            p)+1)))).card ≃
            Fin (u₀+v₀+w₀))
        (_hCaps : capDegreesOf (twoRootSkeleton p (Equiv.refl _))
          {selectedRoots p 0,selectedRoots p 1} e = capDegrees u₀ v₀),
        let T := twoRootSkeleton p (Equiv.refl _)
        let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
        let gDist := ∑ i ∈ U, h i
        let kSlots := carrierSlots T.emptyCuspData U
        let seams := (T.emptyCuspData.internalEdges U).card
        ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
          ∀ (g n : ℕ), graphGenusThreshold gDist kSlots seams u₀ v₀ w₀ U.card ≤ g →
            (∑ i ∈ U,d i) ≤ n → M ≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ) →
            let s := primitiveSaddleX g n
            |∫ x : PositiveLengths (Fintype.card p.Edge), ∑' a : ExteriorInner n p,
              if outsideGenus U a.1 ∈ actualProfileAllocations T U e
                (g-genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h) then
                printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
                  R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x
              else 0 ∂positiveLengthMeasure| ≤ C*(n:ℝ)*s^((((∑ i ∈ U,d i):ℕ):ℤ)-1) *
                patternScale gDist kSlots seams u₀ v₀ w₀ U.card g s) := by
  obtain ⟨_,F,hF,hInt⟩ :=
    actual_ordered_signed_pair_expectation_coefficient W₀ (markedBoundarySource J₀).slices
  have _hPhysical := hInt T₀
  refine ⟨F,hF,?_,?_⟩
  · intro k1 k2 u₀ v₀ w₀ p
    exact actual_signed_ordered_profile_source_envelope W₀ (markedBoundarySource J₀).slices F hF p
  · intro k1 k2 u₀ v₀ w₀ p
    exact actual_signed_ordered_profile_source_integral_envelope W₀
      (markedBoundarySource J₀).slices F hF T₀ p

end WP.V5.Stage1.CuspEndpoint
