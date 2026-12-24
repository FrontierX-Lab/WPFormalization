import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLinearVelocity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTwist

/-! Linearity of the projective velocity on arbitrary real parameter spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

open scoped MatrixGroups

namespace VelocityParameter

local notation "SL₂" => SL(2, ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E → BorderedWP.MarkedRepresentation P L} {x : E}

def matrixDerivative (A : E → SL₂) (x v : E) : Mat :=
  Matrix.of fun i j => fderiv ℝ (fun y => A y i j) x v

theorem velocity_matrix (hu : Regular u x) (b : Word)
    {A : E → SL₂} (hA : Entries A x) (ha : ∀ᶠ y in 𝓝 x, proj (A y) = (u y).val.hom b)
    (v : E) : velocity hu v b = matrixDerivative A x v * ((A x)⁻¹).val := by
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

theorem velocity_add (hu : Regular u x) (v w : E) :
    velocity hu (v + w) = velocity hu v + velocity hu w := by
  funext b
  obtain ⟨A,hA,ha⟩ := hu b
  have he : matrixDerivative A x (v + w) = matrixDerivative A x v + matrixDerivative A x w := by
    ext i j
    exact map_add (fderiv ℝ (fun y => A y i j) x) v w
  rw [Pi.add_apply,velocity_matrix hu b hA ha,velocity_matrix hu b hA ha,
    velocity_matrix hu b hA ha,he,add_mul]

theorem velocity_smul (hu : Regular u x) (t : ℝ) (v : E) :
    velocity hu (t • v) = t • velocity hu v := by
  funext b
  obtain ⟨A,hA,ha⟩ := hu b
  have he : matrixDerivative A x (t • v) = t • matrixDerivative A x v := by
    ext i j
    exact map_smul (fderiv ℝ (fun y => A y i j) x) t v
  rw [Pi.smul_apply,velocity_matrix hu b hA ha,velocity_matrix hu b hA ha,he,smul_mul_assoc]

end VelocityParameter

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
