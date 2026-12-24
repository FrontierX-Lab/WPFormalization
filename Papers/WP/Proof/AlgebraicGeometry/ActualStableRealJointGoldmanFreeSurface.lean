import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClassResidues

/-! Eliminate triangulation dependence using only the oriented conjugacy classes at the ends. -/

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

theorem end_classes_peripheral {R : Cut D j} {S : Cut D k}
    (h : (endClasses R).Perm (endClasses S)) (hp : ∀ a ∈ ends R, Peripheral P a) :
    ∀ b ∈ ends S, Peripheral P b := by
  intro b hb
  have he := h.mem_iff.mpr (List.mem_map_of_mem (f := ConjClasses.mk) hb)
  obtain ⟨a,ha,hab⟩ := List.mem_map.mp he
  obtain ⟨t,ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab)
  obtain ⟨i,d,hd|hd⟩ := hp a ha
  · exact ⟨i,t * d,Or.inl (by rw [← ht,hd]; group)⟩
  exact ⟨i,t * d,Or.inr (by rw [← ht,hd]; group)⟩

theorem surface_residues (hu : Regular u x) (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g)
    (v w : V) {z : Word → ℝ}
    (hz : cup (u x) (velocity hu v) (velocity hu w) = diff z) :
    surfaceFunctional hu R hp w v =
      ((endClasses R).map (residue (u x) (velocity hu v) (velocity hu w) z)).sum :=
  pairing_residues (velocity_cocycle hu v) (velocity_cocycle hu w) hz R
    (peripheral_ends hu v R hp).choose_spec (peripheral_ends hu w R hp).choose_spec

theorem free_surface {α : Type*} (B : FreeGroup α ≃* Word)
    (hu : Regular u x) {R : Cut D j} {S : Cut D k}
    (h : (endClasses R).Perm (endClasses S)) (hp : ∀ g ∈ ends R, Peripheral P g)
    (hs : ∀ g ∈ ends S, Peripheral P g) (v w : V) :
    surfaceFunctional hu R hp w v = surfaceFunctional hu S hs w v := by
  obtain ⟨z,hz⟩ := free_primitive B _ (cup_closed (velocity_cocycle hu v) (velocity_cocycle hu w))
  rw [surface_residues hu R hp v w hz,surface_residues hu S hs v w hz]
  exact (h.map _).sum_eq
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
