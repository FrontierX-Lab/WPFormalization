import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.CoefficientTransfer
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeComponents
import Papers.WP.Proof.Combinatorics.ProfilePower.Compact
import Papers.WP.Proof.Combinatorics.LeadingLimit.Uniform
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryFamily
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Coefficient transfer, saddle normalization and the two profile
bounds on the joint WP geometry. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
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
local notation "M₀" => markedBoundaryFamily J₀
local notation "D₀" => markedBoundarySource J₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀


namespace WP.V5.Stage1.ClassifiedCoefficient

open Set WP.External WP.RandomGeometry WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

theorem wp_classified_parent_coefficient_transfer :
    ∀ (b w : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (_hq : ∀ i, 1 ≤ q i) (_hp : ∀ i, 1 ≤ p i) (L₀ : ℝ) (_hL₀ : 0 ≤ L₀),
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ (g d a₀ n : ℕ) (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
      (∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) →
      2*d+(b+w)+16 ≤ g → a₀ ≤ n → M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      let x := primitiveSaddleX g n
      x ∈ Ioo (0 : ℝ) xCritical ∧
        PowerSeries.coeff (n-a₀) (classifiedGraphSeries jointTheory G₀ b w (g-d) q p Lc Ls) /
          realCoeff (iteratedDeriv 1 (Phi jointTheory g)) (n-1) ≤
            C * x^((a₀ : ℤ)-1) * (classifiedGraphValue jointTheory G₀ b w (g-d) q p Lc Ls x /
              markedF jointTheory g 1 x) :=
  classified_parent_coefficient_transfer jointTheory G₀

end WP.V5.Stage1.ClassifiedCoefficient

namespace WP.Task2.CoefficientsWindows

open Set Filter Asymptotics MeasureTheory WP.External
open scoped _root_.Topology

theorem wp_positive_root_derivative :
    ∀ (gs ns : ℕ → ℕ)
    (xs : ℕ → ℝ) (lam : ℝ) (_hlam : 0<lam)
    (_hg : Tendsto gs atTop atTop)
    (_hn : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (_hx : ∀ᶠ j in atTop, xs j∈Ioo (0 : ℝ) xCritical ∧
      (2*(gs j : ℝ)-1)*Psi (xs j)=(ns j : ℝ)-1),
    Tendsto (fun j => ((iteratedDeriv 2 (Phi jointTheory (gs j)) (xs j)).re /
      (iteratedDeriv 1 (Phi jointTheory (gs j)) (xs j)).re)/((ns j : ℝ)/xs j))
      atTop (𝓝 1) :=
  positive_root_derivative jointTheory

end WP.Task2.CoefficientsWindows

namespace WP.V5.Stage1.ProfilePower

open scoped BigOperators
open Set WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ClassifiedWeight

theorem wp_actual_profile_kernel_polynomial_bound :
    ∀ {r q u0 v0 w : ℕ} (S : CutSkeleton r q) (_hS : S.Connected)
    (U : Finset (Fin q)) (e : Fin (Finset.univ\U).card ≃ Fin (u0+v0+w))
    (_hCaps : capDegreesOf S U e=capDegrees u0 v0) (_hc : U.card=1 ∨ U.card=2)
    (_hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (_hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (_hL0 : 0≤L0) (a b N : ℝ) (_ha : 0<a) (_hb : b<xCritical) (_hN : 0<N),
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∀ (g n : ℕ),
      graphGenusThreshold (∑ i∈U, h i) (carrierSlots S.emptyCuspData U)
        (S.emptyCuspData.internalEdges U).card u0 v0 w U.card≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ)≤N*(g : ℝ) →
      primitiveSaddleX g n∈Icc a b →
      ∀ (x : Fin r → ℝ), (∀ f, x f∈Icc (0 : ℝ) L0) →
      0≤profileKernel jointTheory G₀ S U h d g n (actualProfileAllocations S U e (g-genusDeficit
        r q U h)) x/cuspVolume G₀ g n ∧
      profileKernel jointTheory G₀ S U h d g n (actualProfileAllocations S U e (g-genusDeficit r
        q U h)) x/cuspVolume G₀ g n≤
        C*(g : ℝ)^(2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U :
          ℤ)+(u0 : ℤ)-(w : ℤ)) :=
  actual_profile_kernel_polynomial_bound jointTheory G₀

end WP.V5.Stage1.ProfilePower

namespace WP.V5.Stage1.LeadingLimit

open scoped BigOperators _root_.Topology
open Set Filter WP.External WP.Critical
open WP.V5.Stage1.RootedGenus

theorem wp_actual_complete_kernel_fixed_density_uniform :
    ∀ {r q : ℕ} (S : CutSkeleton r q) (_hS : S.Connected) (U : Finset (Fin q))
    (_hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (_hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (_hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (gs ns : ℕ → ℕ) (_hg : Tendsto gs atTop atTop) (lam : ℝ) (_hlam : 0<lam)
    (_hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (_hL0 : 0≤L0),
    TendstoUniformlyOn (fun j x => (jointKernel jointTheory G₀ S U h d (gs j) (ns j)
      x/cuspVolume G₀ (gs j) (ns j))/
      (ns j : ℝ)^U.card) (fixedModel jointTheory G₀ S U h d lam) atTop {x | ∀ e, x e∈Icc (0 : ℝ)
        L0} :=
  actual_complete_kernel_fixed_density_uniform jointTheory G₀

end WP.V5.Stage1.LeadingLimit
