import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFrameDerivative

/-! The covariant Beltrami equation implies closedness in a parallel frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {z : ℂ} {φ : E × ℂ → ℝ}
    {Ω : ℂ → ℂ →L[ℝ] Mat} {K : ℂ → Mat →L[ℝ] Mat}

local notation "Z₀" => (ver E 1, ver E Complex.I)


def Parallel (Ω : ℂ → ℂ →L[ℝ] Mat) (x : E) (s : (E × ℂ) × (E × ℂ)) (z : ℂ) : Prop :=
  ∃ (φ : E × ℂ → ℝ) (K : ℂ → Mat →L[ℝ] Mat), ContDiff ℝ ∞ φ ∧
    Equation Z₀ (asComplex φ) (x, z) ∧ DifferentiableAt ℝ K z ∧ Function.Injective (K z) ∧
    (∀ᶠ y in 𝓝 z, ∀ w, K y (Ω y w) = beltrami Z₀ s φ (x, y) w) ∧
    (∀ X, fderiv ℝ K z 1 X =
      K z X * frameX Z₀ φ (x, z) - frameX Z₀ φ (x, z) * K z X) ∧
    (∀ X, fderiv ℝ K z Complex.I X =
      K z X * frameY Z₀ φ (x, z) - frameY Z₀ φ (x, z) * K z X)

theorem cross_symmetric (hω : DifferentiableAt ℝ Ω z) {s : (E × ℂ) × (E × ℂ)}
    (h : Parallel Ω x s z) :
    fderiv ℝ Ω z 1 Complex.I = fderiv ℝ Ω z Complex.I 1 := by
  obtain ⟨φ,K,hs,he,hk,hi,hb,h₁,h₂⟩ := h
  have hc := closed_beltrami hs he s
  have hq (w v : ℂ) := deriv_local hs s hk hω w v (hb.mono fun _ ht => ht w)
  apply hi
  unfold covariantClosed at hc
  rw [hq,hq,h₁,h₂,hb.self_of_nhds,hb.self_of_nhds] at hc
  apply sub_eq_zero.mp
  refine Eq.trans ?_ hc
  abel

theorem symmetric {B : ℂ →L[ℝ] ℂ →L[ℝ] Mat}
    (h : B 1 Complex.I = B Complex.I 1) (u v : ℂ) : B u v = B v u := by
  have he (p : ℂ) : p = p.re • (1 : ℂ) + p.im • Complex.I := by
    simp [Complex.real_smul]
  rw [he u,he v]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,h]
  module

theorem primitive_exists {U : Set ℂ} (hU : Convex ℝ U) (ho : IsOpen U)
    (hs : ContDiffOn ℝ ∞ Ω U) {s : (E × ℂ) × (E × ℂ)}
    (hp : ∀ y ∈ U, Parallel Ω x s y) (z : ℂ) :
    ∃ H : ℂ → Mat, H z = 0 ∧ ContDiffOn ℝ ∞ H U ∧ ∀ y ∈ U, HasFDerivAt H (Ω y) y := by
  have hd := hs.differentiableOn (by simp)
  obtain ⟨F,hF⟩ := hU.exists_forall_hasFDerivAt_of_fderiv_symmetric ho hd
    fun y hy => symmetric (cross_symmetric (hd.differentiableAt (ho.mem_nhds hy)) (hp y hy))
  have ht : ContDiffOn ℝ ∞ F U := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen ho]
    exact ⟨fun _ hy => (hF _ hy).differentiableAt.differentiableWithinAt,
      hs.congr (fun _ hy => (hF _ hy).fderiv)⟩
  exact ⟨fun y => F y - F z,sub_self _, ht.sub contDiffOn_const,
    fun y hy => (hF y hy).sub_const _⟩

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
