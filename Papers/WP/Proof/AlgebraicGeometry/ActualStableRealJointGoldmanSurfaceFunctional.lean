import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLinearVelocity

/-! Package the single-cut integral as a skew family of linear functionals. -/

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

theorem trace_add_left (X Y W : Mat) :
    trace (X + Y) W = trace X W + trace Y W := by
  rw [trace_comm,trace_add,trace_comm W X,trace_comm W Y]

theorem trace_smul_left (c : ℝ) (X Y : Mat) :
    trace (c • X) Y = c * trace X Y := by
  rw [trace_comm,trace_smul,trace_comm Y X]

theorem evaluate_mul (c : ℝ) (C : Chain G) (f : Word → Word → ℝ) :
    evaluate C (fun a b => c * f a b) = c * evaluate C f := by
  induction C with
  | nil => simp [evaluate]
  | cons p C ih =>
    simp only [evaluate,List.map_cons,List.sum_cons] at *
    rw [ih]
    ring

theorem total_mul (c : ℝ) (f : Word → Word → ℝ) (R : Cut D j) :
    total (fun a b => c * f a b) R = c * total f R := by
  rcases R with R|R
  · rw [total,total,evaluate_mul,evaluate_mul,mul_add]
  rw [total,total,evaluate_mul,strip,strip,mul_add,mul_sub]

theorem list_mul (c : ℝ) (f : Word → ℝ) (l : List Word) :
    (l.map fun g => c * f g).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,mul_add]


def pairingLeft (R : Cut D j) (ρ : Raw) (T Y : Co) : Co →ₗ[ℝ] ℝ where
  toFun U := pairing R ρ U T Y
  map_add' U V' := by
    have he : cup ρ (U + V') T = fun g k => cup ρ U T g k + cup ρ V' T g k := by
      funext g k
      simp only [cup,Pi.add_apply,trace_add_left]
    rw [pairing_total,pairing_total,pairing_total,he,total_add]
    simp only [penalty,primitive,Pi.add_apply,trace_add_left,List.sum_map_add]
    abel
  map_smul' c U := by
    have he : cup ρ (c • U) T = fun g k => c * cup ρ U T g k := by
      funext g k
      simp only [cup,Pi.smul_apply,trace_smul_left]
    rw [pairing_total,pairing_total,he,total_mul,RingHom.id_apply,smul_eq_mul,mul_sub]
    simp only [penalty,primitive,Pi.smul_apply,trace_smul_left]
    rw [list_mul]

def surfaceFunctional (hu : Regular u x) (R : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) (w : V) : Module.Dual ℝ V :=
  (pairingLeft R (u x) (velocity hu w) (peripheral_ends hu w R hp).choose).comp
    (linearVelocity hu)

theorem surface_integral (hu : Regular u x) (R : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) {v w : V} {I K : Word → Square → Mat}
    (hi : Caps (u x) (velocity hu v) R (segment (velocity hu v)) I)
    (hk : Caps (u x) (velocity hu w) R (segment (velocity hu w)) K) :
    capped R (simplex (u x) (velocity hu v)) (simplex (u x) (velocity hu w)) I K =
      surfaceFunctional hu R hp w v :=
  capped_independent (straight (velocity_cocycle hu v)) (straight (velocity_cocycle hu w))
    hi hk (peripheral_ends hu w R hp).choose_spec

theorem surface_skew (hu : Regular u x) (R : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) (v w : V) :
    surfaceFunctional hu R hp w v = -surfaceFunctional hu R hp v w :=
  relative_skew R (velocity_cocycle hu v) (velocity_cocycle hu w)
    (peripheral_ends hu v R hp).choose_spec (peripheral_ends hu w R hp).choose_spec
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
