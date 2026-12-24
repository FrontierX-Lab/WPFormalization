import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalStableGenusRootedIntegration
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalSimpleOrbitalIntegral
import Papers.WP.Proof.Spectral.Huang.RecordSource.CanonicalTypedCarrierIntegrals
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryFamily
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Rooted simple and fixed-carrier identities on the joint source for every n ≥ 3. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory Filter
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SimpleOneEdge WP.V5.Spectral.RetainedProof
open WP.V5.Spectral.TypedCarrier WP.V5.Stage1.SmallWaist WP.RandomGeometry
open scoped ENNReal BigOperators _root_.Classical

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

set_option maxHeartbeats 3000000 in
-- The specialized formula expands dependent fields of the joint cut geometry.
theorem actual_joint_torus_volume (L : Fin 1 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    wpVolume G₀ 1 1 L = (4 * Real.pi ^ 2 + (L 0) ^ 2) / 48 := by
  exact original_one_holed_torus_orbifold_volume G₀ L hL

set_option maxHeartbeats 3000000 in
-- The specialized formula expands dependent fields of the joint cut geometry.
/-- Each complementary torus contributes once in the original labelled allocation. -/
theorem actual_joint_torus_halves {k g n h a : ℕ} {p : CarrierPattern k}
    (q : ComplementaryAllocation p g n h a) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    labeledBoundaryWeight G₀ q x =
      (1 / 2 : ℝ) ^ q.uncuspedTori.card *
        (((n.factorial : ℝ) / ((a.factorial : ℝ) * ∏ B : p.Block, (q.cusps B).factorial)) *
         (wpVolume G₀ h (a + k) (carrierBoundaryLengths a x) *
          ∏ B : p.Block, if B ∈ q.uncuspedTori then
            (4 * Real.pi ^ 2 + (∑ t, complementaryBoundaryLengths q B x t) ^ 2) / 24
          else wpVolume G₀ (q.genus B) (q.cusps B + B.val.card)
            (complementaryBoundaryLengths q B x)) / cuspVolume G₀ g n) := by
  exact labeled_boundary_weight_torus_halves G₀ q x hx

set_option maxHeartbeats 3000000 in
-- The specialized formula expands dependent fields of the joint cut geometry.
theorem actual_joint_sphere_one_edge (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ o : (T₀).Orbit 0 n 1, ((T₀).coefficient o).toReal *
      ((T₀).cut o).volumeProduct G₀ (fun _ => x)) / cuspVolume G₀ 0 n =
      (1 / 2 : ℝ) * orderedSeparatingTail G₀ 0 n 0 x := by
  exact actual_sphere_simple_one_edge_kernel T₀ n x hx

theorem actual_joint_stable_three (g n : ℕ) (hn : 3 ≤ n) : Stable g n := by
  unfold Stable
  omega

private theorem cusp_ne_one (g n : ℕ) (hn : 3 ≤ n) : (g, n) ≠ (1, 1) := by
  intro h
  have := congrArg Prod.snd h
  change n = 1 at this
  omega

private theorem cusp_ne_two (g n : ℕ) (hn : 3 ≤ n) : (g, n) ≠ (2, 0) := by
  intro h
  have := congrArg Prod.snd h
  change n = 0 at this
  omega

set_option maxHeartbeats 3000000 in
-- The specialized formula expands dependent fields of the joint cut geometry.
theorem actual_joint_simple_law (g n : ℕ) (hn : 3 ≤ n)
    (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : (G₀).Moduli g n (fun _ => 0) =>
      originalSimpleLengthSum (H := H₀) X R f) ∧
    (∫⁻ X : (G₀).Moduli g n (fun _ => 0), originalSimpleLengthSum (H := H₀) X R f
      ∂wpProbability G₀ g n) =
      ∫⁻ x in Icc 0 R, f x * ENNReal.ofReal (x / 2 *
        ((if g = 0 then 0 else huangNonseparatingKernel G₀ g n x) +
          orderedSeparatingTail G₀ g n 0 x)) := by
  exact actual_wp_simple_length_lintegral_all_stable T₀ μ₀ (actual_joint_stable_three g n hn)
    (cusp_ne_one g n hn) (cusp_ne_two g n hn) R f hf

set_option maxHeartbeats 3000000 in
-- The specialized formula expands dependent fields of the joint cut geometry.
theorem actual_joint_simple_density (g n : ℕ) (hn : 3 ≤ n)
    (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : (G₀).Moduli g n (fun _ => 0) =>
      originalSimpleLengthSum (H := H₀) X R f) ∧
    (∫⁻ X : (G₀).Moduli g n (fun _ => 0), originalSimpleLengthSum (H := H₀) X R f
      ∂wpProbability G₀ g n) =
      ∫⁻ x in Icc 0 R, f x * ENNReal.ofReal (x * originalSingleCutDensity T₀ g n x) := by
  exact actual_wp_simple_length_lintegral_complementary T₀ μ₀ (actual_joint_stable_three g n hn)
    (cusp_ne_one g n hn) (cusp_ne_two g n hn) R f hf

set_option maxHeartbeats 3000000 in
-- The specialized formula expands dependent fields of the joint cut geometry.
theorem actual_joint_simple_orbital (g n : ℕ) (hn : 3 ≤ n)
    (f : ℝ → ℝ) (R B : ℝ) (hf : HuangTest f R B) :
    Integrable (fun X => originalSimpleOrbital H₀ (g := g) (n := n) X f R)
      (wpProbability G₀ g n) ∧
    (∫ X, originalSimpleOrbital H₀ (g := g) (n := n) X f R ∂wpProbability G₀ g n) =
      ∫ x in Ioi 0, repetitionSeries f
        (fun y => (if g = 0 then 0 else huangNonseparatingKernel G₀ g n y) +
          orderedSeparatingTail G₀ g n 0 y) x := by
  exact actual_original_simple_orbital_integral_all_stable T₀ μ₀ (actual_joint_stable_three g n hn)
    (cusp_ne_one g n hn) (cusp_ne_two g n hn) f R B hf

set_option maxHeartbeats 3000000 in
-- The specialized formula expands dependent fields of the joint cut geometry.
/-- Every stable fixed carrier with an exterior boundary, on every genus at n ≥ 3. -/
theorem actual_joint_typed_carrier (g n : ℕ) (hn : 3 ≤ n)
    (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Integrable (ambientWPFixedCarrierOrbital A₀ (AC₀).complete_domain W₀
      (actual_joint_stable_three g n hn) h a k f T) (wpProbability G₀ g n) ∧
    (∫ X, ambientWPFixedCarrierOrbital A₀ (AC₀).complete_domain W₀
      (actual_joint_stable_three g n hn) h a k f T X ∂wpProbability G₀ g n) =
      huangCarrierIntegral G₀ M₀ g n h a k hs f T := by
  exact original_wp_fixed_carrier_integral_J15_canonical A₀ (AC₀).complete_domain W₀
    (D₀).slices M₀ (D₀).native T₀ (actual_joint_stable_three g n hn) (cusp_ne_two g n hn)
    h a k hs hk f T B hf

end WP.V5.GenuineChildCut
