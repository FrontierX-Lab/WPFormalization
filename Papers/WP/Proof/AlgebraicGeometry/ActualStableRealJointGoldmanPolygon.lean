import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCup

/-! Triangulate a cut polygon and prove its exact oriented relative boundary in the bar complex. -/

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

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Goldman



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)


def fan (a : Word) : List Word → Chain G
  | [] => []
  | b :: l => (1,a,b) :: fan (a*b) l

def cancel : List Word → Chain G
  | [] => []
  | b :: l => (-1,b,b⁻¹) :: (-1,1,1) :: cancel l

theorem evaluate_fan (l : List Word) (f : Word → ℝ) (a : Word) :
    evaluate (fan a l) (diff f) = (l.map f).sum - f (a*l.prod) + f a := by
  induction l generalizing a with
  | nil => simp [fan,evaluate]
  | cons b l ih =>
    simp only [evaluate,fan,List.map_cons,List.sum_cons,List.prod_cons,one_mul] at *
    rw [ih,diff,mul_assoc]
    ring

theorem evaluate_cancel (l : List Word) (f : Word → ℝ) :
    evaluate (cancel l) (diff f) = - (l.map f).sum - ((l.map Inv.inv).map f).sum := by
  induction l with
  | nil => simp [cancel,evaluate]
  | cons b l ih =>
    simp only [evaluate,cancel,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [diff,mul_inv_cancel,mul_one]
    ring

theorem fan_supported {K : Subgroup Word} {a : Word} {l : List Word}
    (ha : a ∈ K) (h : ∀ b ∈ l, b ∈ K) : Supported (fan a l) K := by
  induction l generalizing a with
  | nil => simp [fan,Supported]
  | cons b l ih =>
    have hb := h b (List.mem_cons_self ..)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ⟨ha,hb⟩
    exact ih (K.mul_mem ha hb) (fun _ hx => h _ (List.mem_cons_of_mem _ hx)) p hm

theorem cancel_supported {K : Subgroup Word} {l : List Word}
    (h : ∀ b ∈ l, b ∈ K) : Supported (cancel l) K := by
  induction l with
  | nil => simp [cancel,Supported]
  | cons b l ih =>
    have hb := h b (List.mem_cons_self ..)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ⟨hb,K.inv_mem hb⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨K.one_mem,K.one_mem⟩
    exact ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)) p hm

structure Polygon (K : Subgroup Word) (pos neg : List Word) where
  ends : List Word
  sides : List Word
  pairs : List Word
  relator : sides.prod = 1
  inside : ∀ a ∈ sides, a ∈ K
  matching : sides.Perm (ends ++ pos ++ pairs ++ (neg ++ pairs).map Inv.inv)

namespace Polygon

variable {K : Subgroup (Deck G.val)} {pos neg : List (Deck G.val)} (R : Polygon K pos neg)

def chain := fan 1 R.sides ++ cancel (neg ++ R.pairs)

theorem ends_inside : ∀ a ∈ R.ends, a ∈ K := by
  intro a ha
  apply R.inside
  exact R.matching.mem_iff.mpr (by simp [ha])

theorem supported : Supported R.chain K := by
  have hn : ∀ b ∈ neg ++ R.pairs, b ∈ K := by
    intro b hb
    have hb' : b⁻¹ ∈ (neg ++ R.pairs).map Inv.inv := List.mem_map_of_mem hb
    have he := R.inside (b⁻¹) (R.matching.mem_iff.mpr (List.mem_append_right _ hb'))
    simpa using K.inv_mem he
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · exact fan_supported K.one_mem R.inside p h
  exact cancel_supported hn p h

theorem boundary (f : Word → ℝ) :
    evaluate R.chain (diff f) = (R.ends.map f).sum + (pos.map f).sum - (neg.map f).sum := by
  have he : ∀ a b : Chain G, evaluate (a ++ b) (diff f) =
      evaluate a (diff f) + evaluate b (diff f) := by
    intro a b
    simp only [evaluate,List.map_append,List.sum_append]
  rw [chain,he,evaluate_fan,evaluate_cancel,R.relator,mul_one,(R.matching.map f).sum_eq]
  simp only [List.map_append,List.sum_append]
  ring

end Polygon


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
