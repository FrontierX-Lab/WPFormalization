import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkSlide

/-! An analytic germ representative exists all along the marking path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric AlgebraicGeometry CategoryTheory
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



local notation "Ref" => CompleteSurface R.val
local notation "p₀" => referenceProjection R

variable (G : ℝ → CompleteSurface R.val ≃ₜ M)
    (hg : Continuous fun q : ℝ × CompleteSurface R.val => G q.1 q.2)

variable [ChartedSpace ℂ M]

def LocalSlide : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, Convex ℝ U ∧ ∀ t ∈ U, ∃ B : ℝ → M ≃ₜ M,
    Continuous (fun q : ℝ × M => B q.1 q.2) ∧ (∀ z, B t z = z) ∧
      ∀ s ∈ U, ∀ i, B s (G s (referenceCentre P i)) = G t (referenceCentre P i) ∧
        PositiveGerm (B s) (G s (referenceCentre P i))

include hg in
theorem regularized_all (hr : Regularized P (G 0)) (h : LocalSlide P G) (s : ℝ) :
    Regularized P (G s) := by
  let U := {x | Regularized P (G x)}
  have hU (x : ℝ) : ∀ᶠ y in 𝓝 x, x ∈ U ↔ y ∈ U := by
    obtain ⟨A,hx,ha,hs⟩ := h x
    have transfer (w z) (hw : w ∈ A) (hz : z ∈ A) (h : w ∈ U) : z ∈ U := by
      obtain ⟨B,hb,h₀,hB⟩ := hs z hz
      exact regularized_step P (G w) (G z) h (B w) (fun i => (hB w hw i).2)
        (slide P G hg ha z hz B hb h₀ (fun t ht i => (hB t ht i).1) w hw)
    filter_upwards [hx] with y hy
    exact ⟨transfer x y (mem_of_mem_nhds hx) hy,transfer y x hy (mem_of_mem_nhds hx)⟩
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (hU x).mono fun _ hy => hy.mp hx
  have hc : IsClosed U := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (hU x).mono fun _ hy => mt hy.mpr hx)
  have hu : U = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨0,hr⟩
  change s ∈ U
  rw [hu]
  exact mem_univ _

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
