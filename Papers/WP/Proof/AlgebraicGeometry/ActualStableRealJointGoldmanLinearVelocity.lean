import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanExactOrigin

/-! Express the chosen projective velocity by a linear map in every local matrix lift. -/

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


def matrixDerivative (A : V → SL₂) (x v : V) : Mat :=
  Matrix.of fun i j => fderiv ℝ (fun y => A y i j) x v

theorem velocity_matrix (hu : Regular u x) (b : Word)
    {A : V → SL₂} (hA : Entries A x) (ha : ∀ᶠ y in 𝓝 x, proj (A y) = (u y).val.hom b)
    (v : V) : velocity hu v b = matrixDerivative A x v * ((A x)⁻¹).val := by
  let γ := Liouville.ray x v
  have hγ : γ 0 = x := ray_zero _ _
  have hd : HasDerivAt γ v 0 := ray_derivative _ _ _
  apply (velocity_along hu γ hγ hd b).unique
  refine ⟨A ∘ γ,?_,fun i j => ?_⟩
  · have ht := hd.continuousAt.tendsto
    rw [hγ] at ht
    exact ht.eventually ha
  have he : DifferentiableAt ℝ (fun z => A z i j) (γ 0) := by
    rw [hγ]
    exact (hA i j).differentiableAt one_ne_zero
  have hh := he.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  rw [hγ] at hh
  rw [Function.comp_apply,hγ,mul_assoc,inv_mul,mul_one]
  exact hh

theorem velocity_add (hu : Regular u x) (v w : V) :
    velocity hu (v + w) = velocity hu v + velocity hu w := by
  funext b
  obtain ⟨A,hA,ha⟩ := hu b
  have he : matrixDerivative A x (v + w) = matrixDerivative A x v + matrixDerivative A x w := by
    ext i j
    exact map_add (fderiv ℝ (fun y => A y i j) x) v w
  rw [Pi.add_apply,velocity_matrix hu b hA ha,velocity_matrix hu b hA ha,
    velocity_matrix hu b hA ha,he,add_mul]

theorem velocity_smul (hu : Regular u x) (t : ℝ) (v : V) :
    velocity hu (t • v) = t • velocity hu v := by
  funext b
  obtain ⟨A,hA,ha⟩ := hu b
  have he : matrixDerivative A x (t • v) = t • matrixDerivative A x v := by
    ext i j
    exact map_smul (fderiv ℝ (fun y => A y i j) x) t v
  rw [Pi.smul_apply,velocity_matrix hu b hA ha,velocity_matrix hu b hA ha,he,smul_mul_assoc]

def linearVelocity (hu : Regular u x) : V →ₗ[ℝ] Co where
  toFun v := velocity hu v
  map_add' := velocity_add hu
  map_smul' := velocity_smul hu

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
