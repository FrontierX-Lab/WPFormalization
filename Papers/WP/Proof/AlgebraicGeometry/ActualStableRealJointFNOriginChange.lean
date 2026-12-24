import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSmoothOrigins

/-! Change the twist centers of a physical coordinate homeomorphism by functions of log lengths. -/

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
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

open scoped Manifold
namespace Origin


def logs (D : ReferencePants G P g) (x : X₀) : L₀ := fun i => Real.log (cuff D i x)

def raw (x : X₀) : L₀ := (F.chart x).val.2

theorem chart_length (x : X₀) (i : Fin d₀) : (F.chart x).val.1 i = cuff D i x := by
  simpa only [cuff,rep_class] using F.actualLength (rep x) i

include F in
theorem logs_regular (u : V → X₀) (x : V)
    (h : ∀ i, ContDiffAt ℝ 1 (cuff D i ∘ u) x) : ContDiffAt ℝ 1 (logs D ∘ u) x := by
  refine contDiffAt_pi.mpr fun i => (h i).log ?_
  dsimp only [Function.comp_apply]
  rw [← chart_length F]
  exact ((F.chart (u x)).property i).ne'

def internal (o : L₀ → L₀) (l : PositiveInternalCuffLengths g n) : L₀ :=
  o fun i => Real.log (l.val i)

theorem internal_continuous {o : L₀ → L₀} (ho : Continuous o) :
    Continuous (internal (g := g) (n := n) o) := by
  refine ho.comp (continuous_pi fun i => Continuous.log ?_ ?_)
  · exact (continuous_apply _).comp continuous_subtype_val
  exact fun l => (l.property i).ne'

theorem regular (o : L₀ → L₀) (ho : Continuous o) (u : V → X₀) (x : V)
    (h : ∀ i, ContDiffAt ℝ 1 (cuff D i ∘ u) x)
    (ht : ContDiffAt ℝ 1 (fun z => raw F (u z) - o (logs D (u z))) x) :
    ContDiffAt ℝ 1
      (coords (F.withContinuousTwistOrigin (internal o) (internal_continuous ho)) ∘ u) x := by
  let F' := F.withContinuousTwistOrigin (internal o) (internal_continuous ho)
  apply contDiffAt_pi.mpr
  intro j
  obtain ⟨b,rfl⟩ := (ordered d₀).surjective j
  cases b with
  | inl i =>
    change ContDiffAt ℝ 1 (fun z => (split g n (coords F' (u z))).1 i) x
    simp only [coords_cuff]
    exact h i
  | inr i =>
    change ContDiffAt ℝ 1 (fun z => (split g n (coords F' (u z))).2 i) x
    simp only [coords,MeasurableEquiv.apply_symm_apply,F',
      BorderedWP.ClassicalFNCoordinates.withContinuousTwistOrigin_apply,
      internal,positiveFNInternalLengths,chart_length F]
    exact contDiffAt_pi.mp ht i

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
