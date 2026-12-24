import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSurfaceFunctional

/-! Determine the scalar–surface difference on the pulled back twist basis. -/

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


def surfaceError (hu : Regular u x) (hx : x ∈ smoothOpen hr i) (N : Scalar hr L)
    (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g) (v : V) : Module.Dual ℝ V :=
  surfaceFunctional hu R hp v + leviMap hx (ContinuousLinearMap.id ℝ V) N v

theorem error_apply (hu : Regular u x) (hx : x ∈ smoothOpen hr i) (N : Scalar hr L)
    (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g) (v w : V) :
    surfaceError hu hx N R hp v w =
      surfaceFunctional hu R hp v w + N.levi i x v w := rfl

theorem error_skew (hu : Regular u x) (hx : x ∈ smoothOpen hr i) (N : Scalar hr L)
    (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g) (v w : V) :
    surfaceError hu hx N R hp v w = -surfaceError hu hx N R hp w v := by
  rw [error_apply,error_apply,surface_skew hu R hp,levi_flip N i x v w,neg_add]

theorem error_integral (hu : Regular u x) (hx : x ∈ smoothOpen hr i)
    (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g) {v w : V}
    {I K : Word → Square → Mat}
    (hi : Caps (u x) (velocity hu v) R (segment (velocity hu v)) I)
    (hk : Caps (u x) (velocity hu w) R (segment (velocity hu w)) K) :
    surfaceError hu hx N R hp w v = 0 ↔
      capped R (simplex (u x) (velocity hu v)) (simplex (u x) (velocity hu w)) I K =
        N.levi i x v w := by
  rw [error_apply,surface_integral hu R hp hi hk,levi_flip N i x w v,← sub_eq_add_neg,sub_eq_zero]

theorem twist_in_kernel (hu : Regular u x) (hx : x ∈ smoothOpen hr i)
    {f : V → ℝ} (h : RatioReadout F f (Z₀) x) (he : N.value i =ᶠ[𝓝 x] f)
    (A : V ≃L[ℝ] V)
    (ha : HasStrictFDerivAt (coords F ∘ (Z₀)) A.toContinuousLinearMap x)
    (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g) (v : V) :
    surfaceError hu hx N R hp v (A.symm (twist j)) = 0 := by
  obtain ⟨γ,hγ,hd,hm,hv⟩ := calibrated_relative F hu hx h he j
  have ht := twist_derivative F (Z₀) j ha.hasFDerivAt.differentiableAt γ hγ
    (hd.differentiableAt one_ne_zero) hm
  rw [ha.hasFDerivAt.fderiv] at ht
  have hw : A.symm (twist j) = deriv γ 0 := A.symm_apply_eq.mpr ht.symm
  obtain ⟨I,hi⟩ := peripheral_caps hu R hp v
  obtain ⟨K,hk⟩ := peripheral_caps hu R hp (deriv γ 0)
  rw [hw,error_skew,neg_eq_zero,error_integral hu hx R hp hi hk]
  exact ((hv R hp v).2 I K hi hk).symm

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
