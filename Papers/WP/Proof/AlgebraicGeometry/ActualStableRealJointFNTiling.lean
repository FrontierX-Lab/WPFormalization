import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNJacobian

/-! Unfolding a weighted algebraic chart by disjoint differentiable branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {d : ℕ} {Q : Type} {p π : RealModel d → Q} {D : Set (RealModel d)}
local notation "E" => RealModel d

/-- Branch images tile the relevant part of a curve chart, up to zero density. -/
structure Tiling (D : Set E) (p π : E → Q) (v : E → ℝ) where
  branch : ℕ → Branch D p π
  disjoint : ∀ {j k}, j ≠ k → Disjoint (branch j).target (branch k).target
  covers : ∀ᵐ y : E, π y ∈ p '' D → v y ≠ 0 → y ∈ ⋃ j, (branch j).target

namespace Tiling

variable {v : RealModel d → ℝ} (T : Tiling D p π v)

def density (x : E) : ℝ≥0∞ := ∑' j : ℕ, (T.branch j).jacobian v x

theorem measurable (hv : Measurable v) : AEMeasurable T.density volume :=
  AEMeasurable.tsum fun j => (T.branch j).jacobian_measurable hv

theorem outside {x : E} (hx : x ∉ D) : T.density x = 0 := by
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  unfold Branch.jacobian
  exact indicator_of_notMem (fun h => hx ((T.branch j).inside h)) _

variable [MeasurableSpace Q]

theorem unfold_measure (hp : Measurable p) (hπ : Measurable π) (hv : Measurable v)
    (hD : MeasurableSet (p '' D)) {A : Set Q} (hA : MeasurableSet A) :
    (∫⁻ x in p ⁻¹' A, T.density x) =
      ((volume.withDensity (fun z => ENNReal.ofReal (v z))).map π) (A ∩ p '' D) := by
  have ht (j : ℕ) : MeasurableSet ((T.branch j).target ∩ π ⁻¹' A) :=
    (T.branch j).target_measurable.inter (hπ hA)
  have hd : Pairwise (fun j k =>
      Disjoint ((T.branch j).target ∩ π ⁻¹' A) ((T.branch k).target ∩ π ⁻¹' A)) :=
    fun _ _ h => (T.disjoint h).mono inter_subset_left inter_subset_left
  unfold density
  rw [Measure.map_apply hπ (hA.inter hD), withDensity_apply _ (hπ (hA.inter hD)),
    lintegral_tsum (fun j => ((T.branch j).jacobian_measurable hv).restrict)]
  simp_rw [fun j => (T.branch j).jacobian_integral v hp hA]
  rw [← lintegral_iUnion ht hd, ← lintegral_indicator (MeasurableSet.iUnion ht),
    ← lintegral_indicator (hπ (hA.inter hD))]
  apply lintegral_congr_ae
  filter_upwards [T.covers] with y hy
  by_cases h : v y = 0
  · simp [indicator, h]
  have iff_mem : y ∈ (⋃ j, (T.branch j).target ∩ π ⁻¹' A) ↔ y ∈ π ⁻¹' (A ∩ p '' D) := by
    constructor
    · intro h'
      obtain ⟨j,hj,ha⟩ := mem_iUnion.mp h'
      exact ⟨ha,(T.branch j).target_subset hj⟩
    · rintro ⟨ha,h'⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hy h' h)
      exact mem_iUnion.mpr ⟨j,hj,ha⟩
  by_cases h' : y ∈ π ⁻¹' (A ∩ p '' D)
  · rw [indicator_of_mem (iff_mem.mpr h'), indicator_of_mem h']
  · rw [indicator_of_notMem (mt iff_mem.mp h'), indicator_of_notMem h']

end Tiling

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
