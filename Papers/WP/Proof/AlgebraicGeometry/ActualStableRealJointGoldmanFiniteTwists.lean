import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFreeSurface

/-! Use strict Levi positivity to test a skew bilinear form on finitely many rotated twists. -/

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

theorem dual_from_twists (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x) (A : V ≃L[ℝ] V)
    (hc : ∀ v k, N.levi i x v (A.symm (twist k)) = A v (ordered d₀ (.inl k)))
    (q : Module.Dual ℝ V) (ht : ∀ k, q (A.symm (twist k)) = 0)
    (hb : ∀ k, q (rot (A.symm (twist k))) = 0) (z : V) : q z = 0 := by
  let f := q.comp A.symm.toContinuousLinearMap.toLinearMap
  let c (k : I₀) := f (Physical.frame (ordered d₀) (.inl k))
  let w := ∑ k, c k • A.symm (twist k)
  have he (u : V) : N.levi i x u w = q u := by
    have h₁ : f (A u) = q u := congrArg q (A.symm_apply_apply u)
    rw [← h₁,dual_lengths f ht]
    change leviMap hx (ContinuousLinearMap.id ℝ V) N u (∑ k, c k • A.symm (twist k)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,smul_eq_mul]
    change c k * N.levi i x u (A.symm (twist k)) = _
    rw [hc,mul_comm]
  have h₀ : q (rot w) = 0 := by
    simp only [w,map_sum,map_smul,hb,smul_zero,Finset.sum_const_zero]
  have hw : w = 0 := by
    by_contra hn
    have hh := hp w hn
    rw [levi_flip,he,h₀,neg_zero] at hh
    exact lt_irrefl _ hh
  rw [← he,hw]
  exact map_zero (leviMap hx (ContinuousLinearMap.id ℝ V) N z)

theorem finite_twists (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x) (A : V ≃L[ℝ] V)
    (hc : ∀ v k, N.levi i x v (A.symm (twist k)) = A v (ordered d₀ (.inl k)))
    (B : V → Module.Dual ℝ V) (hs : ∀ v w, B v w = -B w v)
    (ht : ∀ v k, B v (A.symm (twist k)) = 0)
    (hb : ∀ k l : I₀, k < l → B (rot (A.symm (twist k))) (rot (A.symm (twist l))) = 0)
    (v z : V) : B v z = 0 := by
  apply dual_from_twists hx hp A hc _ (ht v) _ z
  intro k
  rw [hs,neg_eq_zero]
  apply dual_from_twists hx hp A hc _ (ht _) _ v
  intro l
  rcases lt_trichotomy k l with h|rfl|h
  · exact hb _ _ h
  · linarith only [hs (rot (A.symm (twist k))) (rot (A.symm (twist k)))]
  rw [hs,hb l k h,neg_zero]
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
