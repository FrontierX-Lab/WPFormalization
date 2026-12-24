import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFullIntegral

/-! Lift the identity through a real central extension over a freely marked deck group. -/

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


def Central (G : CofiniteSurfaceGroup) := Deck G.val × ℝ

@[instance_reducible]
def centre (f : Word → Word → ℝ) (hf : ∀ a b c, barBoundary f a b c = 0) :
    Group (Central G) := by
  letI : Mul (Central G) := ⟨fun a b => (a.1*b.1,a.2+b.2-f a.1 b.1)⟩
  letI : One (Central G) := ⟨(1,f 1 1)⟩
  letI : Inv (Central G) := ⟨fun a => (a.1⁻¹, f 1 1 - a.2 + f a.1⁻¹ a.1)⟩
  refine Group.ofLeftAxioms ?_ ?_ ?_
  · rintro ⟨a,r⟩ ⟨b,s⟩ ⟨c,t⟩
    change (a*b*c,r+s-f a b+t-f (a*b) c) = (a*(b*c),r+(s+t-f b c)-f a (b*c))
    refine Prod.ext (mul_assoc _ _ _) ?_
    change r+s-f a b+t-f (a*b) c = r+(s+t-f b c)-f a (b*c)
    have h := hf a b c
    unfold barBoundary at h
    linarith only [h]
  · rintro ⟨a,r⟩
    have h := hf 1 1 a
    simp only [barBoundary,one_mul] at h
    change (1*a,f 1 1+r-f 1 a) = (a,r)
    rw [one_mul]
    congr 1
    linarith only [h]
  rintro ⟨a,r⟩
  change (a⁻¹*a,f 1 1-r+f a⁻¹ a+r-f a⁻¹ a) = (1,f 1 1)
  rw [inv_mul_cancel]
  congr 1
  ring

theorem free_primitive {α : Type*} (B : FreeGroup α ≃* Word) (f : Word → Word → ℝ)
    (hf : ∀ a b c, barBoundary f a b c = 0) : ∃ z : Word → ℝ, f = diff z := by
  let _ : Group (Central G) := centre f hf
  let p : Central G →* Word := ⟨⟨Prod.fst,rfl⟩,fun _ _ => rfl⟩
  let q : FreeGroup α →* Central G := FreeGroup.lift fun a => (B (FreeGroup.of a),0)
  have hp : p.comp q = B.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply]
    unfold q
    rw [FreeGroup.lift_apply_of]
    rfl
  let t := q.comp B.symm.toMonoidHom
  have ht (a : Word) : (t a).1 = a := by
    change (p.comp q) (B.symm a) = a
    rw [hp]
    exact B.apply_symm_apply a
  refine ⟨fun a => (t a).2,?_⟩
  funext a b
  rw [diff,map_mul]
  change f a b = (t b).2 - ((t a).2 + (t b).2 - f (t a).1 (t b).1) + (t a).2
  rw [ht,ht]
  ring
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
