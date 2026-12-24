import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanVariation

/-! A frame variation on the lifted surface computes the actual closed Goldman pairing. -/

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


def EquivariantAtlas (D : ReferencePants G P g) (φ : S.Index → Model d₀ × ℂ → ℝ)
    (u : V → Raw) : Prop :=
  ∃ (U : Set ℂ) (o : ℂ) (δ : Word → ℂ → ℂ) (γ : Word → ℝ → ℂ)
    (T : Word → Word → Square → ℂ) (Z : V → ℂ → Mat),
    Regions U o δ γ T ∧
    (∀ v, ContDiffOn ℝ ∞ (Z v) U ∧ Variation u x v U δ (Z v)) ∧
    ∀ j : Fin d₀, ∃ (R : Cut D j) (s : ℝ),
      s * s = 1 ∧ ends R = [] ∧ CellAtlas S φ R s T (fun v => fderiv ℝ (Z v))

theorem agreement_of_variation (hx : x ∈ smoothOpen hr i)
    (h : letI := S.finite; Hyperbolic S.curvature φ)
    (hc : EquivariantAtlas S D φ u) (l : Fin d₀) :
    Agreement hr D N i hu l := by
  obtain ⟨U,o,δ,γ,T,Z,hrg,hZ,hc⟩ := hc
  obtain ⟨R,s,hs,he,ha⟩ := hc l
  let B := fun v a b => based o (Z v) ∘ T a b
  have hp (v) := based_paths hu (hZ v).2 hrg (hZ v).1
  have hb (v a b) : ContDiff ℝ ∞ (B v a b) := ((hp v).2 a b).1
  have hd (v y) (hy : y ∈ U) : HasFDerivAt (based o (Z v)) (fderiv ℝ (Z v) y) y :=
    (((hZ v).1.differentiableOn (by simp)).differentiableAt
      (hrg.2.1.mem_nhds hy)).hasFDerivAt.sub_const _
  have ht : Tiling S φ R s B := by
    refine tiling_of_atlas S hd ?_ ha
    intro a b
    obtain ⟨ht,hm,_⟩ := hrg.2.2.2.2.2 a b
    exact ⟨ht,hm⟩
  refine ⟨R,s,hs,fun w => ⟨0,?_,fun v => ?_⟩⟩
  · simp [EndCondition,he]
  have hq := closed_periods (hp v) (hp w) R he 0
  rw [shifted_pairing (velocity_cocycle hu v) (velocity_cocycle hu w) _ _ R he,
    compare S h hb ht] at hq
  rw [levi_trace S hx h,← hq,← mul_assoc,hs,one_mul]
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
