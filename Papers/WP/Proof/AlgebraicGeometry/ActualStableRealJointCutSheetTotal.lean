import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetAction

/-! Finiteness and normalization of the atlas of distinct calibrated charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ

variable (A : sheetTurnCover h p q)
local notation "Slot" => Σ i : A.I, Sheet h (A.seed i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞}

theorem sheetTurnWeight_finite (x : X₀) (hx : Active h p q x) :
    ∃ S : Finset (Slot), ∀ᶠ y in 𝓝 x, ∀ i, i ∉ S →
      sheetTurnWeight h A i y = 0 ∨ sheetTurnAngle h A i y ∉ Icc (-1) 1 := by
  classical
  obtain ⟨j,hj⟩ := A.cover x hx
  let S := before A.key (A.key j + 1)
  choose T hT using fun i => sheetRest_finite h (A.seed i) x
  have hu : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, ∀ b, b ∉ T i →
      b.val.1 y = 0 ∨
      b.val.2 y ∉ Icc (-1) 1 :=
    (eventually_all_finset S).mpr fun i _ => hT i
  refine ⟨S.sigma T,?_⟩
  filter_upwards [(sheetMass_continuous h (A.seed j)).continuousAt.eventually (lt_mem_nhds hj),
    hu] with y hy hu i hi
  by_cases hv : i.1 ∈ S
  · have ht : i.2 ∉ T i.1 := fun ht => hi (Finset.mem_sigma.mpr ⟨hv,ht⟩)
    exact (hu _ hv _ ht).imp (fun hz => mul_eq_zero_of_right _ hz) id
  have hk : A.key j < A.key i.1 :=
    lt_of_not_ge fun h' => hv ((mem_before _).mpr (Nat.lt_succ_of_le h'))
  have hs : sheetTurnScale h A i.1 y = 0 :=
    allocation_stop A.key (v := fun k => sheetMass h (A.seed k) y) hy.le hk
  exact Or.inl (mul_eq_zero_of_left hs _)

theorem sheetTurnScale_total (x : X₀) (hx : Active h p q x) :
    ∑' i, sheetTurnScale h A i x * sheetMass h (A.seed i) x = 1 := by
  obtain ⟨j,hj⟩ := A.cover x hx
  let v (i) := sheetMass h (A.seed i) x
  let S := before A.key (A.key j + 1)
  have hv : ∀ i, i ∉ S → sheetTurnScale h A i x * sheetMass h (A.seed i) x = 0 := by
    intro i hi
    have hk : A.key j < A.key i :=
      lt_of_not_ge fun h' => hi ((mem_before _).mpr (Nat.lt_succ_of_le h'))
    exact mul_eq_zero_of_left (allocation_stop A.key (v := v) hj.le hk) _
  have he : ∏ i ∈ S, (1 - activate (v i)) = 0 := by
    refine Finset.prod_eq_zero (i := j) ((mem_before _).mpr (Nat.lt_succ_self _)) ?_
    rw [activate_one (show 1 ≤ v j from hj.le),sub_self]
  rw [tsum_eq_sum hv]
  exact (allocation_sum A.key v (A.key j + 1)).trans (by rw [he,sub_zero])

theorem sheetTurnWeight_total (x : X₀) (hx : Active h p q x) :
    ∑' i, sheetTurnWeight h A i x * turnWindow (sheetTurnAngle h A i x) = 1 := by
  let f (i : Slot) := sheetTurnWeight h A i x * turnWindow (sheetTurnAngle h A i x)
  have hf : Summable f := by
    obtain ⟨S,hS⟩ := sheetTurnWeight_finite h A x hx
    refine summable_of_ne_finset_zero (s := S) fun i hi => ?_
    unfold f
    rcases hS.self_of_nhds i hi with ht|ht
    · rw [ht,zero_mul]
    rw [turnWindow_zero (fun h => ht (Ioo_subset_Icc_self h)),mul_zero]
  change ∑' i, f i = 1
  rw [hf.tsum_sigma,← sheetTurnScale_total h A x hx]
  refine tsum_congr fun i => ?_
  unfold sheetMass
  rw [← tsum_mul_left]
  exact tsum_congr fun b => mul_assoc _ _ _

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
