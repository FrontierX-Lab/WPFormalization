import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCriterion

/-! Derivatives of matrix periods in a local trivialization of the adjoint bundle. -/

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



open scoped ComplexConjugate
open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {z : ℂ} {φ : E × ℂ → ℝ}
    {Ω : ℂ → ℂ →L[ℝ] Mat} {K : ℂ → Mat →L[ℝ] Mat}

local notation "Z₀" => (ver E 1, ver E Complex.I)


theorem coordinate_smooth (h : ContDiff ℝ ∞ φ)
    (s : (E × ℂ) × (E × ℂ)) (w : ℂ) (i l : Fin 2) :
    ContDiff ℝ ∞ (fun p => beltrami Z₀ s φ p w i l) := by
  have ht : ContDiff ℝ ∞ (fun p => root φ p * mu Z₀ s (asComplex φ) p * conj w) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have hμ := dz_smooth (lift_smooth (asComplex_smooth (x := p) h.contDiffAt) Z₀ s)
      (mirror Z₀)
    exact ((root_smooth h.contDiffAt).mul hμ).mul contDiffAt_const
  have hr := Complex.reCLM.contDiff.comp ht
  have hi := Complex.imCLM.contDiff.comp ht
  fin_cases i <;> fin_cases l
  · exact hr
  · exact hi.sub (contDiff_const (c := (0 : ℝ)))
  · exact hi.add (contDiff_const (c := (0 : ℝ)))
  · exact hr.neg

theorem entry (A : ℂ → Mat) (h : DifferentiableAt ℝ A z) (i l : Fin 2) (v : ℂ) :
    (fderiv ℝ A z v) i l = fderiv ℝ (fun t => A t i l) z v := by
  let L : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i l)
  exact (congrArg (fun D : ℂ →L[ℝ] ℝ => D v)
    (L.hasFDerivAt.comp z h.hasFDerivAt).fderiv).symm

theorem deriv_local (h : ContDiff ℝ ∞ φ) (s : (E × ℂ) × (E × ℂ))
    (hk : DifferentiableAt ℝ K z) (hω : DifferentiableAt ℝ Ω z) (w v : ℂ)
    (he : ∀ᶠ t in 𝓝 z, K t (Ω t w) = beltrami Z₀ s φ (x, t) w) :
    partialMat (ver E v) (fun p => beltrami Z₀ s φ p w) (x, z) =
      K z (fderiv ℝ Ω z v w) + fderiv ℝ K z v (Ω z w) := by
  let A (t : ℂ) := K t (Ω t w)
  have h₁ := hω.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
  have h₂ := hk.hasFDerivAt.clm_apply h₁
  have hm : fderiv ℝ A z v =
      K z (fderiv ℝ Ω z v w) + fderiv ℝ K z v (Ω z w) := by
    rw [show fderiv ℝ A z = _ from h₂.fderiv]
    simp
  rw [← hm]
  ext i l
  rw [entry A h₂.differentiableAt]
  let b (p : E × ℂ) := beltrami Z₀ s φ p w i l
  have hb : (fun y => A y i l) =ᶠ[𝓝 z] Relative.restrict x b :=
    he.mono fun _ hy => congrArg (fun m : Mat => m i l) hy
  rw [hb.fderiv_eq]
  exact (congrFun (Relative.restrict_dir x (coordinate_smooth h s w i l) v) z).symm

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
