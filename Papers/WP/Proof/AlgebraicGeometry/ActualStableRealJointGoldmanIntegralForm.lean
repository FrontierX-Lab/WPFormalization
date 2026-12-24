import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuffIntegral

/-! Reconstruct the Levi form on arbitrary tangent pairs using one signed cut for each cuff. -/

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


local notation "rot" => SmoothCurves.rotation (WP.dimension g n)

def integralForm (hu : Regular u x) (cuts : ∀ j, Cut D j)
    (hp : ∀ j, ∀ g ∈ ends (cuts j), Peripheral P g) (v w : V) :=
  ∑ j, (cuffIntegral F hu (cuts j) (hp j) v * angleVelocity F (Z₀) x w j -
    cuffIntegral F hu (cuts j) (hp j) w * angleVelocity F (Z₀) x v j)

theorem integral_levi (hu : Regular u x) (hx : x ∈ smoothOpen hr i) {f : V → ℝ}
    (h : RatioReadout F f (Z₀) x) (he : N.value i =ᶠ[𝓝 x] f)
    (cuts : ∀ j, Cut D j) (hp : ∀ j, ∀ g ∈ ends (cuts j), Peripheral P g) (v w : V) :
    integralForm F hu cuts hp v w = N.levi i x v w := by
  rw [calibrated_levi F hx h he]
  simp only [integralForm,cuff_value]

theorem integral_recut (hu : Regular u x) (cuts alt : ∀ j, Cut D j)
    (hp : ∀ j, ∀ g ∈ ends (cuts j), Peripheral P g)
    (hs : ∀ j, ∀ g ∈ ends (alt j), Peripheral P g) (v w : V) :
    integralForm F hu cuts hp v w = integralForm F hu alt hs v w := by
  simp only [integralForm,cuff_value]

theorem integral_gram (hu : Regular u x) (cuts : ∀ j, Cut D j)
    (hp : ∀ j, ∀ g ∈ ends (cuts j), Peripheral P g) (v : V) :
    integralForm F hu cuts hp v (rot v) =
      4 * (∑ j, measuredD (measurements D (Z₀)) x v j *
        conj (measuredD (fun k z => raw F ((Z₀) z) k) x v j)).im := by
  rw [integralForm,Complex.im_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [cuff_value,cuff_value,Complex.mul_im,Complex.conj_im,Complex.conj_re]
  simp only [measuredD,angleVelocity,measurements,dir]
  ring

theorem integral_positive (hu : Regular u x)
    (h : RealPeriods (measurements D (Z₀)) (fun j z => raw F ((Z₀) z) j) x)
    (cuts : ∀ j, Cut D j) (hp : ∀ j, ∀ g ∈ ends (cuts j), Peripheral P g)
    {v : V} (hv : v ≠ 0) : 0 < integralForm F hu cuts hp v (rot v) := by
  rw [integral_gram]
  exact mul_pos (by norm_num) (period_energy h hv)

theorem integral_nondegenerate (hu : Regular u x)
    (h : RealPeriods (measurements D (Z₀)) (fun j z => raw F ((Z₀) z) j) x)
    (cuts : ∀ j, Cut D j) (hp : ∀ j, ∀ g ∈ ends (cuts j), Peripheral P g)
    {v : V} (hv : ∀ w, integralForm F hu cuts hp v w = 0) : v = 0 := by
  by_contra hh
  exact (integral_positive F hu h cuts hp hh).ne' (hv _)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
