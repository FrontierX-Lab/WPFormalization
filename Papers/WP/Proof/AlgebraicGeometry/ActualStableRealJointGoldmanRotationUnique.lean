import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleIntegral

/-! Uniqueness of a rotation invariant skew form from its physical twist contractions. -/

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


local notation "rot" => SmoothCurves.rotation d₀

theorem twist_contraction (hx : x ∈ smoothOpen hr i) {f : V → ℝ}
    (h : RatioReadout F f m x) (he : N.value i =ᶠ[𝓝 x] f) (A : V ≃L[ℝ] V)
    (ha : HasStrictFDerivAt (coords F ∘ m) A.toContinuousLinearMap x) (v : V) (k : I₀) :
    N.levi i x v (A.symm (twist k)) = A v (ordered d₀ (.inl k)) := by
  obtain ⟨γ,hγ,hd,hm,hv⟩ := calibrated_motion F hx h he k
  have ht := twist_derivative F m k ha.hasFDerivAt.differentiableAt γ hγ
    (hd.differentiableAt one_ne_zero) hm
  rw [ha.hasFDerivAt.fderiv] at ht
  have hw : A.symm (twist k) = deriv γ 0 := A.symm_apply_eq.mpr ht.symm
  rw [hw,hv,cuff_derivative F m k ha.hasFDerivAt.differentiableAt,ha.hasFDerivAt.fderiv]
  rfl

theorem rotation_unique (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x) (A : V ≃L[ℝ] V)
    (hc : ∀ v k, N.levi i x v (A.symm (twist k)) = A v (ordered d₀ (.inl k)))
    (B : V → Module.Dual ℝ V) (ht : ∀ v k, B v (A.symm (twist k)) = 0)
    (hb : ∀ v w, B (rot v) (rot w) = B v w) (v z : V) : B v z = 0 := by
  let f := (B v).comp A.symm.toContinuousLinearMap.toLinearMap
  let c (k : I₀) := f (Physical.frame (ordered d₀) (.inl k))
  let w := ∑ k, c k • A.symm (twist k)
  have he (u : V) : N.levi i x u w = B v u := by
    have h₁ : f (A u) = B v u := congrArg (B v) (A.symm_apply_apply u)
    rw [← h₁,dual_lengths f (ht v)]
    change leviMap hx (ContinuousLinearMap.id ℝ V) N u (∑ k, c k • A.symm (twist k)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,smul_eq_mul]
    change c k * N.levi i x u (A.symm (twist k)) = _
    rw [hc,mul_comm]
  have h₀ : B (rot v) w = 0 := by
    simp only [w,map_sum,map_smul,ht,smul_zero,Finset.sum_const_zero]
  have hw : w = 0 := by
    by_contra hn
    have hh := hp w hn
    rw [levi_flip,he,← hb,rotation_two,map_neg,h₀,neg_zero,neg_zero] at hh
    exact lt_irrefl _ hh
  rw [← he,hw]
  exact map_zero (leviMap hx (ContinuousLinearMap.id ℝ V) N z)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
