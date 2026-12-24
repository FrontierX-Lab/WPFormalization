import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFilling

/-! Skew symmetry of the relative Goldman form, including nonempty peripheral ends. -/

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

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


variable {j : Fin (WP.dimension g n)} {ρ : BorderedWP.MarkedRepresentation P L}
    {U T X Y : Deck G.val → Mat} {a b : Deck G.val → ℝ → Mat}
    {B H : Deck G.val → Deck G.val → Square → Mat}

theorem surface_swap (A B : Square → Mat) : surface A B = -surface B A := by
  have hh (p : Square) : flux A B p = -flux B A p := by
    rw [flux,flux,trace_comm,trace_comm (part A _ _),neg_sub]
  simp only [surface,hh,intervalIntegral.integral_neg]

theorem capped_swap (R : Cut D j) (B H : Word → Word → Square → Mat)
    (I K : Word → Square → Mat) : capped R B H I K = -capped R H B K I := by
  have hp (l : List Word) : (l.map fun g => surface (I g) (K g)).sum =
      -(l.map fun g => surface (K g) (I g)).sum := by
    induction l with
    | nil => simp
    | cons g _ ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,surface_swap (I g)]
      abel
  rw [capped,capped,cells_sum,cells_sum,hp,neg_add]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rw [surface_swap,mul_neg]

theorem relative_skew (R : Cut D j) (hu : Cocycle ρ U) (ht : Cocycle ρ T)
    (hx : EndCondition ρ (ends R) U X) (hy : EndCondition ρ (ends R) T Y) :
    pairing R ρ U T Y = -pairing R ρ T U X := by
  rw [capped_explicit R hu ht hx hy,capped_explicit R ht hu hy hx,capped_swap]

theorem pairing_total (R : Cut D j) (ρ : Raw) (U T Y : Co) :
    pairing R ρ U T Y = total (cup ρ U T) R - penalty ρ (ends R) U Y := by
  cases R <;> rfl

theorem relative_null (R : Cut D j) (ht : Cocycle ρ T)
    (hy : EndCondition ρ (ends R) T Y) (Z : Mat) : pairing R ρ (cob ρ Z) T Y = 0 := by
  rw [pairing_total,cup_left ht,total_diff,penalty_left hy,sub_self]

theorem relative_gauge (R : Cut D j) (hu : Cocycle ρ U) (T Y : Co) (Z : Mat) :
    pairing R ρ U (T + cob ρ Z) (fun g => Y g + Z) = pairing R ρ U T Y := by
  have he : cup ρ U (T + cob ρ Z) = fun g k =>
      cup ρ U T g k + diff (primitive ρ U Z) g k :=
    funext fun g => funext fun k => (cup_add _ _ _ _ g k).trans (congrArg _ (cup_cob hu Z g k))
  rw [pairing_total,pairing_total,he,total_add,total_diff]
  simp only [penalty,primitive_add,List.sum_map_add]
  ring

theorem relative_compact (R : Cut D j) (hu : pathData ρ U a B) (ht : pathData ρ T b H)
    {I K : Word → Square → Mat} (hi : Caps ρ U R a I) (hk : Caps ρ T R b K)
    {Z : Mat} (he : U = cob ρ Z) : capped R B H I K = 0 := by
  obtain ⟨hy,hq⟩ := capped_pairing R hu ht hi hk
  have hc : Cocycle ρ T := by
    intro g k
    have eq := congrFun (ht.2 g k).2.2.1 1
    have eq' := congrFun (ht.2 g k).2.2.2.1 1
    have he' : b (g * k) 1 = T g + act (ρ.val.hom g) (b k 1) := eq'.symm.trans eq
    rwa [(ht.1 _).2.2,(ht.1 _).2.2] at he'
  rw [hq,he,relative_null R hc hy]

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
