import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetIndex
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetBox
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckGateClip

/-! Uniform finiteness after the quotient by identical phase and sheetRest functions. -/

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

theorem sheetRest_finite (x : X₀) :
    ∃ S : Finset (Sheet h A), ∀ᶠ y in 𝓝 x, ∀ b, b ∉ S →
      b.val.1 y = 0 ∨ b.val.2 y ∉ Icc (-1) 1 := by
  classical
  let _ := (C₀).action
  let _ : ProperlyDiscontinuousSMul (B₀) (X₀) :=
    actual_fixed_bordered_marking_properlyDiscontinuous A.F (M₀) (fun _ => le_rfl)
  let _ : LocallyCompactSpace (PositiveFNDomain g n) :=
    (fnPositiveCone_open g n).locallyCompactSpace
  let _ : LocallyCompactSpace (X₀) := A.F.chart.isOpenEmbedding.locallyCompactSpace
  obtain ⟨K,hK,hs⟩ := sheetRest_compact h A
  obtain ⟨U,hc,hU⟩ := exists_compact_mem_nhds x
  let W : Set B₀ := {b | ((b • ·) '' U ∩ K).Nonempty}
  have hw : W.Finite := finite_disjoint_inter_image hc hK
  refine ⟨hw.toFinset.image (sheet h A),?_⟩
  filter_upwards [hU] with y hy b hb
  obtain ⟨b,rfl⟩ := sheet_surjective h A b
  change sheetRest h A (move (P₀) 0 C₀ b y) = 0 ∨ phase h A (move (P₀) 0 C₀ b y) ∉ Icc (-1) 1
  by_cases hz : sheetRest h A (move (P₀) 0 C₀ b y) = 0
  · exact Or.inl hz
  right
  intro ht
  obtain ⟨c,hg,hl,hp,hr⟩ := Outside.gate_clip A.F p q (move (P₀) 0 C₀ b y) A.j
  have hc : sheet h A (c*b) = sheet h A b := by
    apply (sheet_eq h A _ _).mpr
    intro z
    rw [show move (P₀) 0 C₀ (c*b) z = move (P₀) 0 C₀ c (move (P₀) 0 C₀ b z) from
      (C₀).action.mul_smul _ _ _]
    simp only [sheetRest,hl,hg,phase,hp,and_self]
  apply hb
  refine Finset.mem_image.mpr ⟨c*b,hw.mem_toFinset.mpr ?_,hc⟩
  have hh := (sheet_eq h A _ _).mp hc y
  refine ⟨_,⟨y,hy,rfl⟩,hs _ (hh.1.trans_ne hz) (hh.2.symm ▸ ht) ?_⟩
  change ∀ i, i ≠ A.j → |raw (intrinsicFN A.F) (move (P₀) 0 C₀ (c*b) y) i| ≤
    cuff A.D i (move (P₀) 0 C₀ (c*b) y)
  rw [show move (P₀) 0 C₀ (c*b) y = move (P₀) 0 C₀ c (move (P₀) 0 C₀ b y) from
    (C₀).action.mul_smul _ _ _]
  simp only [hl]
  exact hr


end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
