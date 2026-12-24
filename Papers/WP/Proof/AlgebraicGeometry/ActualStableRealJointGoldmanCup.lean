import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTwist

/-! Pair the relative bar chain with the infinitesimal holonomy and its coboundaries. -/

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


def cob (ρ : Raw) (X : Mat) : Co := fun a => X - act (ρ.val.hom a) X

def cup (ρ : Raw) (U T : Co) (a b : Word) := trace (U a) (act (ρ.val.hom a) (T b))

def primitive (ρ : Raw) (U : Co) (X : Mat) (a : Word) :=
  trace (U a) (act (ρ.val.hom a) X)

def diff (f : Word → ℝ) (a b : Word) := f b - f (a*b) + f a

theorem cup_cob {ρ : Raw} {U : Co} (h : Cocycle ρ U) (X : Mat) (a b : Word) :
    cup ρ U (cob ρ X) a b = diff (primitive ρ U X) a b := by
  simp only [cup,cob,diff,primitive,map_sub,trace_sub,h a b,map_mul,act_mul]
  rw [trace_comm (_ + _),trace_add,trace_comm _ (U a),trace_act,
    trace_comm _ (U b)]
  ring

theorem cob_add (ρ : Raw) (X Y : Mat) : cob ρ (X + Y) = cob ρ X + cob ρ Y := by
  funext a
  simp only [cob,map_add,Pi.add_apply]
  abel

theorem cup_add (ρ : Raw) (U T T' : Co) (a b : Word) :
    cup ρ U (T + T') a b = cup ρ U T a b + cup ρ U T' a b := by
  simp only [cup,Pi.add_apply,map_add,trace_add]

theorem primitive_add (ρ : Raw) (U : Co) (X Y : Mat) (a : Word) :
    primitive ρ U (X + Y) a = primitive ρ U X a + primitive ρ U Y a := by
  simp only [primitive,map_add,trace_add]

theorem axis_primitive (ρ : Raw) (U : Co) (a : Word) (A : SL₂)
    (ha : NormalizesImageAxis ρ.val a A) :
    primitive ρ U (generator A) a = trace (U a) (generator A) := by
  rw [primitive,ha.2,generator_fix]

abbrev Chain (G : CofiniteSurfaceGroup) := List (ℝ × Deck G.val × Deck G.val)

def evaluate (c : Chain G) (f : Word → Word → ℝ) : ℝ :=
  (c.map fun p => p.1 * f p.2.1 p.2.2).sum

theorem evaluate_add (c : Chain G) (f h : Word → Word → ℝ) :
    evaluate c (fun a b => f a b + h a b) = evaluate c f + evaluate c h := by
  induction c with
  | nil => simp [evaluate]
  | cons p c ih =>
    simp only [evaluate,List.map_cons,List.sum_cons,mul_add] at *
    rw [ih]
    ring

def Supported (c : Chain G) (K : Subgroup Word) : Prop :=
  ∀ p ∈ c, p.2.1 ∈ K ∧ p.2.2 ∈ K

theorem evaluate_cob {ρ : Raw} {U T : Co} (h : Cocycle ρ U) {c : Chain G}
    {K : Subgroup Word} (hc : Supported c K) (X : Mat) (ht : ∀ b ∈ K, T b = cob ρ X b) :
    evaluate c (cup ρ U T) = evaluate c (diff (primitive ρ U X)) := by
  unfold evaluate
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [← cup_cob h]
  simp only [cup,ht p.2.2 (hc p hp).2]

def relative (ρ : Raw) (c : Chain G) (m : List Word) (U T : Co) (X : Mat) :=
  evaluate c (cup ρ U T) - (m.map (primitive ρ U X)).sum

theorem relative_cob {ρ : Raw} {U T : Co} (h : Cocycle ρ U) {c : Chain G}
    {K : Subgroup Word} (hc : Supported c K) (X : Mat) (ht : ∀ b ∈ K, T b = cob ρ X b)
    {m : List Word} {a : Word} {s : ℝ}
    (hb : ∀ f : Word → ℝ, evaluate c (diff f) = (m.map f).sum + s * f a) :
    relative ρ c m U T X = s * primitive ρ U X a := by
  rw [relative,evaluate_cob h hc X ht,hb,add_sub_cancel_left]


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
