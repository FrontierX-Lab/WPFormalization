import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueRenormalized
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedScalarDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesTraceError

/-! The annular integral reads the exact jump of the renormalized primitive. -/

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
open scoped Real
open Metric
open Drop.PuncturedStokes
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
variable {R c : ℝ} {D d : ℂ → ℝ} {v : ℂ}

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere.Lift
variable {M : Type} {pr J : ℂ → M} {b : ℂ → ℂ}
  {F H : ℂ → Mat} {f : ℂ → ℝ}
local notation "𝔻" => ball (0 : ℂ) 1
local notation "β₀" => traceOn 𝔻 pr J F H f

open Physical.Liouville.Puncture

theorem trace_period (hl : liftsForm 𝔻 pr F H f)
    (hF : ∀ p ∈ 𝔻, ContDiffAt ℝ ∞ F p)
    (hH : ∀ p ∈ 𝔻, ContDiffAt ℝ ∞ H p)
    (hf : ∀ p ∈ 𝔻, ContDiffAt ℝ ∞ f p)
    (hb : ∀ v : ℂ, v.re < R → Surface.Sphere.Lift.Branch 𝔻 pr (J ∘ Complex.exp) b v)
    (hj : ∀ v : ℂ, v.re < R →
      renormalized X (H ∘ b) (f ∘ b) (v + 2 * ↑π * Complex.I) =
        renormalized X (H ∘ b) (f ∘ b) v + c)
    (hg : ∀ Z ∈ [F ∘ b,H ∘ b], ∃ (C : ℝ) (N : ℕ) (r : ℝ), 0 < C ∧
      ∀ v : ℂ, v.re < r → -π ≤ v.im → v.im ≤ π → ∀ u : ℂ, ‖u‖ ≤ 1 →
        ‖fderiv ℝ Z v u‖ ≤ C * (1 + |v.re|) ^ N * Real.exp v.re) :
    ∃ ε > 0, Tendsto (fun m : ℕ => ∫ w in ball (0 : ℂ) ε,
      Plane.exterior (annulus (m + 1)) β₀ w) atTop (𝓝 c) := by
  obtain ⟨d,hd⟩ := Surface.Sphere.scalar_descent hj
  let e := fun w => β₀ w - ((c / (2 * π)) • angular w + fderiv ℝ d w)
  have hs (v : ℂ) (hv : v.re < R) :
      ContDiffAt ℝ ∞ (F ∘ b) v ∧ ContDiffAt ℝ ∞ (H ∘ b) v := by
    obtain ⟨ha,hm,_⟩ := hb v hv
    have h := ha.contDiffAt (n := ∞) |>.restrict_scalars ℝ
    exact ⟨(hF _ hm).comp v h,(hH _ hm).comp v h⟩
  have hx (w : ℂ) (hn : w ≠ 0) (hw : (Complex.log w).re < R) :
      ContinuousAt β₀ w ∧ ContDiffAt ℝ ∞ d w ∧
        e w (Complex.I * w) = trace ((F ∘ b) (Complex.log w) - X)
          (fderiv ℝ (H ∘ b) (Complex.log w) Complex.I) := by
    have h := hb _ hw
    obtain ⟨hc,ht⟩ := trace_angle hl hF hH hf h
    obtain ⟨hr,he⟩ := renorm_angle hd hw (hs _ hw).2
      ((hf _ h.2.1).comp _ (h.1.contDiffAt.restrict_scalars ℝ)) (F ∘ b)
    rw [Complex.exp_log hn] at hc ht hr he
    refine ⟨hc,hr,?_⟩
    simp only [e,_root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      angular_tangent hn,mul_one,ht,he]
  refine period_beta (f := d) (e := e) ?_ ?_
  · filter_upwards [near_log R] with w hw
    obtain ⟨hc,hr,_⟩ := hx w hw.1 hw.2
    exact ⟨hc,hr, by unfold e; abel⟩
  · apply (trace_error hs hg X).congr'
    filter_upwards [near_log R] with w hw
    exact (hx w hw.1 hw.2).2.2.symm

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
