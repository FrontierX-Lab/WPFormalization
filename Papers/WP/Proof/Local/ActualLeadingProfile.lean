import Papers.WP.Proof.Combinatorics.ProfilePower.Compact
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.NonleadingPositive
import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.NonleadingPositive
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.PositiveSignedDisjoint
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.LeadingPositive
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Profile bounds and leading signed pair factorization on the physical WP sequence. -/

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

namespace WP.V5.AHPairWindows

open scoped _root_.Topology ENNReal BigOperators
open Set
open WP.External
open WP.RandomGeometry
open WP.Critical
open WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ClassifiedWeight
open Filter
open MeasureTheory
open WP
open WP.External.HyperbolicPacking
open WP.V5.Local
open WP.V5.Local.Joint
open WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral
open WP.V5.GenuineChildCut
open WP.V5.OrbitalVolume
open WP.V5.Stage1
open WP.V5.Stage1.JointTopology
open WP.V5.AHJointKernel
open WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton
open WP.V5.AHJointAllocation
open WP.V5.CutEdgeReindex
open WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.PairHistogram
open WP.V5.Stage1.LeadingLimit
open WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.NonsimpleFunctional
open WP.V5.Stage1.ParentBudget
open WP.V5.NSSecond
open WP.V5.DenseNonsimpleL1
open WP.V5.OrbitalPartition
open WP.V5.HuangLinearity
open WP.V5.DenseOverlap
open WP.V5.Stage1.OrbitalEndpoint
open WP.V5.CoefficientsVolume
open WP.V5.Stage1.ProfilePower

set_option maxHeartbeats 4000000 in
-- The joint geometry unfolds through all profile and allocation indices.
/-- The physical profile exponent for both one and two carriers. -/
theorem joint_profile_kernel_bound {r q u0 v0 w : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (e : Fin (Finset.univ \ U).card ≃ Fin (u0 + v0 + w))
    (hCaps : capDegreesOf S U e = capDegrees u0 v0) (hc : U.card = 1 ∨ U.card = 2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) (a b N : ℝ) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∀ (g n : ℕ),
      graphGenusThreshold (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card u0 v0 w U.card≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ)≤N*(g : ℝ) →
      primitiveSaddleX g n∈Icc a b →
      ∀ (x : Fin r → ℝ), (∀ f, x f∈Icc (0 : ℝ) L0) →
      0≤profileKernel jointTheory (G₀) S U h d g n (actualProfileAllocations S U e
        (g-genusDeficit r q U h)) x / cuspVolume (G₀) g n ∧
      profileKernel jointTheory (G₀) S U h d g n (actualProfileAllocations S U e (g-genusDeficit
        r q U h)) x / cuspVolume (G₀) g n≤
        C*(g : ℝ)^(2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U :
          ℤ)+(u0 : ℤ)-(w : ℤ)) :=
  actual_profile_kernel_polynomial_bound jointTheory (G₀) S hS U e hCaps hc hCover h d hRoot
    L0 hL0 a b N ha hb hN

set_option maxHeartbeats 4000000 in
-- The joint geometry unfolds through all profile and allocation indices.
/-- All nonleading strata have the same linear genus budget. -/
theorem joint_nonleading_cut_bound (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam
  : 0 < lam)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C)
    (hfn : ∀ t, 0 ≤ f t) (hqn : ∀ t, 0 ≤ q t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ((cuspVolume (G₀) (gs i) (ns i))⁻¹) *
        originalHuangDisjointCutStratumVolume (markedBoundaryFamily J₀) (T₀) false (gs i) (ns i)
          f q T ≤
      ENNReal.ofReal (K * (gs i : ℝ)) :=
  original_nonleading_huang_cut_volume_positive_bound W₀ (markedBoundarySource J₀).slices
    (markedBoundaryFamily J₀) (markedBoundarySource J₀).native T₀
    gs ns hg lam hlam hd f q T B C hf hq hfn hqn

set_option maxHeartbeats 4000000 in
-- The joint geometry unfolds through all profile and allocation indices.
/-- The admissible orbital sum is uniform over each physical length box. -/
theorem joint_nonleading_pattern_bound (m : ℕ) {k1 k2 : ℕ}
    (p : SlotPattern (k1 + k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (T S B C W : ℝ) (hW : 0 ≤ W)
    (hf : HuangTest f T B) (hq : HuangTest q S C)
    (hfn : ∀ t, 0 ≤ f t) (hqn : ∀ t, 0 ≤ q t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, ∀ x ∈ physicalBox (Fintype.card p.Edge) W,
      ENNReal.ofReal ((cuspVolume (G₀) (gs i) (ns i))⁻¹) *
        (∑'a : (Fin (Fintype.card (Vertex p) + 1) → ℕ) ×
            (Fin (ns i) → Fin (Fintype.card (Vertex p) + 1)),
          nonleadingAdmissibleOrbitalKernel (markedBoundaryFamily J₀) (gs i) m p a (Equiv.refl
            _) x f q T S) ≤
      ENNReal.ofReal (K * (gs i : ℝ)) :=
  actual_nonleading_orbital_pattern_positive_bound W₀ (markedBoundarySource J₀).slices
    (markedBoundaryFamily J₀) (markedBoundarySource J₀).native
    m p gs ns hg lam hlam hd f q T S B C W hW hf hq hfn hqn

set_option maxHeartbeats 4000000 in
-- The joint geometry unfolds through all profile and allocation indices.
/-- Both signed tests use the same original WP probability measure. -/
theorem joint_signed_pair_moment (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam :
  0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    let μ := fun m => wpProbability (G₀) (gs m) (ns m)
    let D := fun m X => disjointTracePairSum ((A₀).model (gs m) (ns m) X) f q T
    let E := fun m X => intersectingPairSum ((A₀).model (gs m) (ns m) X) f q T
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ m in atTop, Integrable (E m) (μ m) ∧ Integrable (D m) (μ m) ∧
      (∫ X, |E m X| ∂μ m) ≤ K * B * C * (gs m : ℝ)) ∧
    Tendsto (fun m => (∫ X, D m X ∂μ m) / (gs m : ℝ) ^ 2) atTop
      (𝓝 (nonsimpleFunctional (markedBoundaryFamily J₀) lam f T * nonsimpleFunctional
        (markedBoundaryFamily J₀) lam q T)) :=
  original_positive_signed_disjoint_nonsimple_mixed A₀ (AC₀).complete_domain W₀
    (markedBoundarySource J₀).slices
    (markedBoundaryFamily J₀) (markedBoundarySource J₀).native T₀
    gs ns hg lam hlam hd f q T B C hf hq

set_option maxHeartbeats 4000000 in
-- The joint geometry unfolds through all profile and allocation indices.
/-- The two leading factors use the same labelled bordered family. -/
theorem joint_signed_leading_factorization (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam :
  ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    let L := fun i => signedHuangDisjointCutStratumExpectation (markedBoundaryFamily J₀) (T₀)
      true (gs i) (ns i) f q T
    let E := fun i => signedHuangDisjointCutStratumExpectation (markedBoundaryFamily J₀) (T₀)
      false (gs i) (ns i) f q T
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, |E i| ≤ K * (gs i : ℝ)) ∧
    (∀ᶠ i in atTop,
      (∫ X, disjointTracePairSum ((A₀).model (gs i) (ns i) X) f q T
        ∂wpProbability (G₀) (gs i) (ns i)) = L i + E i) ∧
    Tendsto (fun i => L i / (gs i : ℝ) ^ 2) atTop
      (𝓝 (nonsimpleFunctional (markedBoundaryFamily J₀) lam f T * nonsimpleFunctional
        (markedBoundaryFamily J₀) lam q T)) :=
  original_positive_signed_leading_cut_expectation A₀ (AC₀).complete_domain W₀
    (markedBoundarySource J₀).slices
    (markedBoundaryFamily J₀) (markedBoundarySource J₀).native T₀
    gs ns hg lam hlam hd f q T B C hf hq

end WP.V5.AHPairWindows
