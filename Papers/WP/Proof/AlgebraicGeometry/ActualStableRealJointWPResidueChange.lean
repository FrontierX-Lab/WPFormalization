import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueForm

/-! Cancellation of the affine jumps on branch changes and pullback of the trace form. -/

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



variable {ρ : BorderedWP.MarkedRepresentation P L} {U W : Deck G.val → Mat}
    {a : Deck G.val} {X Y : Mat} {z : Deck G.val → ℝ}

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
variable {F H : ℂ → Mat} {p : ℂ} {f : ℂ → ℝ}

theorem form_change {F' H' : ℂ → Mat} {f' : ℂ → ℝ}
    (hH : DifferentiableAt ℝ H p) (hf : DifferentiableAt ℝ f p)
    (hF' : F' p = U a + act (ρ.val.hom a) (F p))
    (hH' : ∀ᶠ q in 𝓝 p, H' q = W a + act (ρ.val.hom a) (H q))
    (hf' : ∀ᶠ q in 𝓝 p, f' q = traceJump ρ U z a (H q) + f q) :
    traceForm F' H' f' p = traceForm F H f p := by
  let A := (act (ρ.val.hom a)).toContinuousLinearMap
  have ha := A.hasFDerivAt.comp p hH.hasFDerivAt
  have hb : HasFDerivAt H' (A.comp (fderiv ℝ H p)) p :=
    (ha.const_add (W a)).congr_of_eventuallyEq hH'
  have hc : HasFDerivAt f' (((dot (U a)).comp (A.comp (fderiv ℝ H p))) + fderiv ℝ f p) p :=
    ((((dot (U a)).hasFDerivAt.comp p ha).sub_const (z a)).add hf.hasFDerivAt).congr_of_eventuallyEq
      hf'
  ext w
  rw [traceForm_eval, traceForm_eval, hb.fderiv, hc.fderiv, hF']
  change trace (U a + act (ρ.val.hom a) (F p)) (act (ρ.val.hom a) (fderiv ℝ H p w)) -
    (trace (U a) (act (ρ.val.hom a) (fderiv ℝ H p w)) + fderiv ℝ f p w) = _
  rw [trace_comm (_ + _), trace_add, trace_act, trace_comm _ (U a), trace_comm _ (F p)]
  ring

theorem form_pull {τ : ℂ → ℂ} (ht : DifferentiableAt ℝ τ p)
    (hH : DifferentiableAt ℝ H (τ p)) (hf : DifferentiableAt ℝ f (τ p)) :
    traceForm (F ∘ τ) (H ∘ τ) (f ∘ τ) p =
      (traceForm F H f (τ p)).comp (fderiv ℝ τ p) := by
  ext v
  rw [ContinuousLinearMap.comp_apply, traceForm_eval, traceForm_eval,
    fderiv_comp p hH ht, fderiv_comp p hf ht]
  rfl

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
