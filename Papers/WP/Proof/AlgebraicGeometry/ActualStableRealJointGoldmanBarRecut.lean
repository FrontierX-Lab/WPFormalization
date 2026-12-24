import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRotationUnique

/-! Verify invariance under a bar-chain filling between cuts with permuted peripheral words. -/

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


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "M₀" => BorderedWP.Moduli P L
variable {J : Identification g C} {H : BorderedWP.Moduli P L → ℝ}


open scoped ComplexConjugate
variable {a b : Fin (WP.dimension g n) → Pair P L}


variable {j : Fin (WP.dimension g n)}


variable {k : Fin (WP.dimension g n)}

def barBoundary (f : Word → Word → ℝ) (a b c : Word) :=
  f b c - f (a * b) c + f a (b * c) - f a b

theorem cup_closed {ρ : Raw} {U T : Co} (hu : Cocycle ρ U) (ht : Cocycle ρ T)
    (a b c : Word) : barBoundary (cup ρ U T) a b c = 0 := by
  rw [barBoundary,cup,cup,cup,cup,hu a b,ht b c,map_mul,act_mul,map_add,trace_add_left,
    trace_add,trace_act]
  ring

def Recut (R : Cut D j) (S : Cut D k) : Prop :=
  (ends R).Perm (ends S) ∧
    ∃ c : List (ℝ × Word × Word × Word), ∀ f : Word → Word → ℝ,
      total f R - total f S =
        (c.map fun p => p.1 * barBoundary f p.2.1 p.2.2.1 p.2.2.2).sum

theorem recut_total {R : Cut D j} {S : Cut D k} (h : Recut R S)
    {ρ : Raw} {U T : Co} (hu : Cocycle ρ U) (ht : Cocycle ρ T) :
    total (cup ρ U T) R = total (cup ρ U T) S := by
  obtain ⟨c,hc⟩ := h.2
  apply sub_eq_zero.mp
  rw [hc]
  have hz (l : List (ℝ × Word × Word × Word)) :
      (l.map fun p => p.1 * barBoundary (cup ρ U T) p.2.1 p.2.2.1 p.2.2.2).sum = 0 := by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.map_cons,List.sum_cons,cup_closed hu ht,mul_zero,zero_add,ih]
  exact hz c

theorem recut_surface (hu : Regular u x) {R : Cut D j} {S : Cut D k} (h : Recut R S)
    (hp : ∀ g ∈ ends R, Peripheral P g) (hs : ∀ g ∈ ends S, Peripheral P g) (v w : V) :
    surfaceFunctional hu R hp w v = surfaceFunctional hu S hs w v := by
  let U := velocity hu v
  let T := velocity hu w
  let X := (peripheral_ends hu v R hp).choose
  let Y := (peripheral_ends hu w R hp).choose
  let Y' := (peripheral_ends hu w S hs).choose
  have hx : EndCondition (u x) (ends R) U X := (peripheral_ends hu v R hp).choose_spec
  have hy : EndCondition (u x) (ends R) T Y := (peripheral_ends hu w R hp).choose_spec
  have hz : EndCondition (u x) (ends S) T Y' := (peripheral_ends hu w S hs).choose_spec
  change pairing R (u x) U T Y = pairing S (u x) U T Y'
  rw [pairing_total,pairing_total,recut_total h (velocity_cocycle hu v) (velocity_cocycle hu w)]
  apply congrArg (fun a => total (cup (u x) U T) S - a)
  have he : penalty (u x) (ends R) U Y = penalty (u x) (ends R) U Y' := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    exact primitive_independent (u x) U T b (X b) (Y b) (Y' b) (hx b hb) (hy b hb)
      (hz b (h.1.mem_iff.mp hb))
  exact he.trans (h.1.map (fun b => primitive (u x) U (Y' b) b)).sum_eq

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
