import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetInvariant

/-! A countable cover by full charts containing all short geodesics. -/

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

variable (A : Phase h p q)

theorem sheetMass_large (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q)
    (x : X₀) (hx : Active h p q x) : ∃ B : Phase h p q, 1 < sheetMass h B x := by
  obtain ⟨E,l,_,he,hl⟩ := active_frame h hs hp x hx
  obtain ⟨D,j,hj,he',hw⟩ := Outside.full_pants E l he x (hl.trans_le (min_le_left _ _))
  obtain ⟨F⟩ := every_chart h D
  have hl : cuff D j x < turnRadius := by
    rw [← Outside.distance_cuff,he',Outside.distance_cuff]
    exact hl
  let t := raw (intrinsicFN F) x j / cuff D j x
  let k : ℤ := -⌊t⌋
  have ht : t + k ∈ Ioo (-1:ℝ) 1 := by
    simp only [k,Int.cast_neg,Set.mem_Ioo]
    constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]
  have ht' := turnWindow_pos ht
  let E₀ := turnCost j (fun i => cuff D i x) 0
  obtain ⟨m,hm⟩ := exists_nat_gt (max (max (1+E₀) (1 / (turnRadius - cuff D j x)))
    (1 / turnWindow (t + k)))
  simp only [max_lt_iff] at hm
  let B : Phase h p q := ⟨D,F,j,hj,m⟩
  have hv : sheetRest h B x = (m:ℝ) := by
    unfold sheetRest
    rw [Outside.gate_one _ _ _ _ hw,mul_one]
    change m * Real.smoothTransition (m - E₀) *
      Real.smoothTransition (m * (turnRadius - cuff D j x)) = (m:ℝ)
    rw [Real.smoothTransition.one_of_one_le (by linarith [hm.1.1] : 1 ≤ (m:ℝ) - E₀),
      Real.smoothTransition.one_of_one_le ((div_lt_iff₀ (sub_pos.mpr hl)).mp hm.1.2).le,
      mul_one,mul_one]
  obtain ⟨b,hb⟩ := waistTurn_integer F j k
  refine ⟨B,lt_of_lt_of_le ?_ ((sheetMass_summable h B x).le_tsum (sheet h B b) fun a _ =>
    sheetMassTerm_nonneg h B a x)⟩
  have he : move (P₀) 0 C₀ b x = waistTurn B.F B.j k x := (hb x).symm
  simp only [sheetMassTerm,sheet,sheetPair,Function.comp_apply,he,sheetRest_shift,phase_shift,hv]
  exact (div_lt_iff₀ ht').mp hm.2

structure sheetTurnCover (p q : Fin n) where
  I : Type
  key : I ↪ ℕ
  seed : I → Phase h p q
  cover : ∀ x, Active h p q x → ∃ i, 1 < sheetMass h (seed i) x

theorem sheetTurn_cover (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) :
    Nonempty (sheetTurnCover h p q) := by
  classical
  let _ : SecondCountableTopology (X₀) :=
    (actualWPStableFN g n h 0 (fun _ => le_rfl)).chart.isEmbedding.secondCountableTopology
  let U (B : Phase h p q) := {x | 1 < sheetMass h B x}
  have hu (B) : IsOpen (U B) := isOpen_lt continuous_const (sheetMass_continuous h B)
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable U hu
  let _ : Countable T := hT.to_subtype
  obtain ⟨e,hE⟩ := Countable.exists_injective_nat T
  refine ⟨⟨T,⟨e,hE⟩,Subtype.val,fun x hx => ?_⟩⟩
  have hx' : x ∈ ⋃ B ∈ T, U B := by
    rw [he]
    exact Set.mem_iUnion.mpr (sheetMass_large h hs hp x hx)
  obtain ⟨B,hB,hxB⟩ := Set.mem_iUnion₂.mp hx'
  exact ⟨⟨B,hB⟩,hxB⟩

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
