import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSurfaceError

/-! Reduce the remaining difference between two skew forms to their length directions. -/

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


variable {d : ℕ}
local notation "E" => RealModel d

def waistBasis (A : E ≃L[ℝ] E) (k : Fin d) :=
  A.symm (Physical.frame (ordered d) (.inl k))

theorem skew_reduce (A : E ≃L[ℝ] E) (B : E → Module.Dual ℝ E)
    (hb : ∀ v w, B v w = -B w v) (ht : ∀ v k, B v (A.symm (twist k)) = 0)
    (hl : ∀ k l, B (waistBasis A k) (waistBasis A l) = 0) (v w : E) : B v w = 0 := by
  have he (u z : E) : B u z = ∑ k, A z (ordered d (.inl k)) * B u (waistBasis A k) := by
    let f := (B u).comp A.symm.toContinuousLinearMap.toLinearMap
    have h₁ : f (A z) = B u z := congrArg (B u) (A.symm_apply_apply z)
    rw [← h₁,dual_lengths f (ht u)]
    rfl
  rw [he]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hb,he (waistBasis A k)]
  simp only [hl,mul_zero,Finset.sum_const_zero,neg_zero]

theorem skew_single (h : d = 1) (A : E ≃L[ℝ] E) (B : E → Module.Dual ℝ E)
    (hb : ∀ v w, B v w = -B w v) (j : Fin d) (ht : ∀ v, B v (A.symm (twist j)) = 0)
    (v w : E) : B v w = 0 := by
  have he (k : Fin d) : k = j := by
    apply Fin.ext
    omega
  apply skew_reduce A B hb _ _ v w
  · intro u k
    rw [he k]
    exact ht u
  intro k l
  rw [he k,he l]
  linarith only [hb (waistBasis A j) (waistBasis A j)]

theorem single_integral (hu : Regular u x) (hx : x ∈ smoothOpen hr i)
    (hd : d₀ = 1) {f : V → ℝ} (h : RatioReadout F f (Z₀) x)
    (he : N.value i =ᶠ[𝓝 x] f) (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g)
    {v w : V} {I K : Word → Square → Mat}
    (hi : Caps (u x) (velocity hu v) R (segment (velocity hu v)) I)
    (hk : Caps (u x) (velocity hu w) R (segment (velocity hu w)) K) :
    capped R (simplex (u x) (velocity hu v)) (simplex (u x) (velocity hu w)) I K =
      N.levi i x v w := by
  obtain ⟨h₁,h₂⟩ := ratio_equations F hx h he
  obtain ⟨A,hA,_⟩ := N.regular i hx _ h₁ h₂
  apply (error_integral hu hx R hp hi hk).mp
  exact skew_single hd A _ (error_skew hu hx N R hp) j (twist_in_kernel F hu hx h he A hA R hp) w v

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
