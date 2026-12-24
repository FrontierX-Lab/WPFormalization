import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedPenaltySectorBound
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedPenaltyAlgebra
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalSymmetryIntegral
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedRootedGrouping
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.UnorderedRootedCount
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CheapRegion
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts

/-! Actual marked WP sectors in the penalty allocation and symmetry integrals. -/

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

namespace WP.V5.DenseGeometry

open Set MeasureTheory
open scoped BigOperators ENNReal
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.CompetingCuts
open OrderedRootedAllocations

theorem joint_unordered_penalty_sector_upper :
    ∀ {g n r h l v₀ w₀ : ℕ}
    (_hst : Stable g n) (_hn : 1 ≤ n) (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0))
    (_hr : 1 ≤ r) (θ L : ℝ) (_hL : 0 ≤ L),
    (∫⁻ X, unorderedPenaltySectorCount (T₀) (r:=r) h l v₀ w₀ θ L X ∂wpProbability (G₀) g n) ≤
      ENNReal.ofReal ((Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) *
        orderedPenaltySectorVolume (G₀) g n r h l v₀ w₀ θ) :=
  unordered_penalty_sector_upper T₀ R₀ μ₀

end WP.V5.DenseGeometry

namespace WP.V5.DenseGeometry

open scoped BigOperators
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.Stage1.GraphLabels

theorem joint_penalty_ordered_allocation_sum :
    ∀ (g n r h l v w : ℕ) (p q : Fin w → ℕ) (_hr : l+2*v+∑ i,p i=r) (_hP : Stable g n) (θ : ℝ),
    (Nat.card (CuffAssignments r (orderedBranchDegree (l:=l) (v:=v) p)) : ℝ) *
      (∑ σ : Fin n → Fin ((l+v)+w+1), penaltyRawVolumeTerm jointTheory h l v w p q θ
        (cutCuspHistogram σ)) /
      (volumeModel jointTheory g n *
        (r.factorial:ℝ)*(l.factorial:ℝ)*(v.factorial:ℝ)*(w.factorial:ℝ)) =
        actualOrderedPenaltyZeroVolumeFactor jointTheory (G₀) g n h l v w p q θ :=
  penalty_ordered_allocation_sum jointTheory G₀

end WP.V5.DenseGeometry

namespace WP.V5.DenseGeometry

open Set MeasureTheory
open scoped BigOperators ENNReal
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.CompetingCuts OrderedRootedAllocations

open Classical in
theorem joint_unordered_penalty_sector_symmetry_integral_upper :
    ∀ {g n r h l v₀ w₀ : ℕ} (_hst : Stable g n) (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0))
    (_hr : 1 ≤ r) (θ L : ℝ),
    (∫⁻ X, unorderedPenaltySectorCount (T₀) (r:=r) h l v₀ w₀ θ L X ∂wpProbability (G₀) g n) ≤
      ((G₀).wpMeasure g n (fun _ => 0) univ)⁻¹ *
      ∑ q : Fin w₀ → Fin (g+1), ∑ p : Fin w₀ → Fin (r+1),
        if AllowedShape g r h l v₀ w₀ (fun j => (p j).val) (fun j => (q j).val) then
          (ENNReal.ofReal (allocationDivisor l v₀ w₀ (fun j => (p j).val)))⁻¹ *
            ∑ σ : Fin n → Fin ((l+v₀)+w₀+1), orderedPenaltyIntegralTerm (G₀) q p σ h θ L
        else 0 :=
  unordered_penalty_sector_symmetry_integral_upper T₀ R₀ μ₀

end WP.V5.DenseGeometry

namespace WP.V5.DenseGeometry

open Set MeasureTheory
open scoped BigOperators ENNReal
open WP WP.External WP.Critical
open WP.V5.CompetingCuts

theorem joint_unordered_penalty_sector_catalogue_upper {g n r h l v₀ w₀ : ℕ} {θ : ℝ} (hr : 1 ≤
  r) :
    ∀ (_hst : Stable g n) (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0))
    (Z : Finset (OrderedRootedCatalogue g n r l v₀ w₀))
    (_hZ : ∀ t : ActualPenaltyPresentations (T₀) g n r h l v₀ w₀ θ,
      actualPenaltyPresentationCode (T₀) hr t ∈ Z)
    (L : ℝ),
    (∫⁻ X, unorderedPenaltySectorCount (T₀) (r:=r) h l v₀ w₀ θ L X ∂wpProbability (G₀) g n) ≤
      ((G₀).wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
        (((l.factorial*v₀.factorial*w₀.factorial : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ A ∈ Z,
            ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
              sumLengthTest r L x * ENNReal.ofReal ((A.cutData h).volumeProduct (G₀) x) *
                ∏ i, ENNReal.ofReal (x i)) :=
  unordered_penalty_sector_catalogue_upper T₀ hr R₀ μ₀

end WP.V5.DenseGeometry

namespace WP.V5.DenseGeometry

open Set MeasureTheory
open scoped BigOperators ENNReal
open WP WP.External WP.Critical WP.V5.CompetingCuts

theorem joint_unordered_penalty_expectation_eq :
    ∀ {g n r : ℕ} (_hst : Stable g n)
    (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0)) (h a : ℕ) (L : ℝ),
    (∫⁻ X, unorderedPenaltyCount (T₀) (r:=r) X h a L ∂wpProbability (G₀) g n) =
      ((G₀).wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
        ∑ o : (T₀).Orbit g n r,
          (Nat.card (PenaltyCentralComponents ((T₀).cut o) h a) : ℝ≥0∞) *
          (T₀).coefficient o *
          ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
            sumLengthTest r L x * ENNReal.ofReal (((T₀).cut o).volumeProduct (G₀) x) *
              ∏ i, ENNReal.ofReal (x i) :=
  unordered_penalty_expectation_eq T₀ R₀ μ₀

end WP.V5.DenseGeometry

namespace WP.V5.DenseGeometry

open WP.External WP.Critical
open Finset
open scoped BigOperators

theorem joint_actual_cheap_region_topology :
    ∀ {g n r : ℕ} (o : (T₀).Orbit g n r)
    (c : Fin ((T₀).cut o).components) (_hc : ∀ e : Fin r, ∃! b : Fin 2, ((T₀).cut o).edgeVertex
      (e,b) = c)
    (ℓ β u : ℝ) (_hℓ : 0 ≤ ℓ) (_hu : 0 < u) (_hβu : 4 * Real.pi * u ≤ β)
    (_hCheap : ℓ + β * CutGraphData.cuspCount ((T₀).cut o) c ≤
      u * (2 * Real.pi * ((reducedCutComplexity ((T₀).cut o) c : ℝ) +
        CutGraphData.cuspCount ((T₀).cut o) c))),
    let d := reducedCutComplexity ((T₀).cut o) c
    let θ := 2 * Real.pi * u / (β - 2 * Real.pi * u)
    1 ≤ d ∧ (CutGraphData.cuspCount ((T₀).cut o) c : ℝ) ≤ θ * d ∧
      ℓ ≤ 4 * Real.pi * u * d ∧ θ ≤ 1 ∧
      (((T₀).cut o).genus c = 0 → 3 ≤ r) :=
  actual_cheap_region_topology T₀

end WP.V5.DenseGeometry
