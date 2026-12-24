import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSeparation

/-! The two adjacent cut components land on opposite sides of a local circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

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


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

local notation "A₀" => φ '' ball (0 : ℂ) 1
local notation "B₀" => φ '' closedBall (0 : ℂ) 1


include hr hφ in
theorem opposite :
    ((∀ z ∈ componentRegion a s.left, p z ∈ A₀) ∧
      (∀ z ∈ componentRegion a s.right, p z ∉ B₀)) ∨
    ((∀ z ∈ componentRegion a s.left, p z ∉ B₀) ∧
      (∀ z ∈ componentRegion a s.right, p z ∈ A₀)) := by
  let c := a.axis 0
  let w := ρ (circleParam 0)
  have hw : (w : ℂ) ∈ sphere (0 : ℂ) 1 := w.property
  have hc : p c = φ w := by simpa [c,w] using read_axis_all E φ ρ hr 0
  let U := axisWall a ∪ componentRegion a s.left ∪ componentRegion a s.right
  have hU : U ∈ 𝓝 c := axis_adjacent s
  have hv (z : ℍ) (hz : z ∈ axisWall a) : p z ∈ φ '' sphere (0 : ℂ) 1 := by
    obtain ⟨t,rfl⟩ := hz
    have he := read_axis_all E φ ρ hr (t / a.period)
    rw [div_mul_cancel₀ _ a.period_pos.ne'] at he
    exact ⟨_,(ρ _).property,he.symm⟩
  have hf : p '' U ∈ 𝓝 (p c) :=
    (E.isOpenMap.comp (projection_local R).isOpenMap).image_mem_nhds hU
  rw [hc] at hf
  have hg := hφ.continuous.continuousAt.preimage_mem_nhds hf
  rcases component_side E φ hφ ρ hr s.left with h|h <;>
    rcases component_side E φ hφ ρ hr s.right with k|k
  · rw [← frontier_closedBall _ one_ne_zero,frontier_eq_closure_inter_closure] at hw
    obtain ⟨z,⟨x,hx,he⟩,hz⟩ := mem_closure_iff_nhds.mp hw.2 _ hg
    exfalso
    apply hz
    apply hφ.injective.mem_set_image.mp
    rw [← he]
    rcases hx with (hx | hx) | hx
    · exact Set.image_mono sphere_subset_closedBall (hv x hx)
    · exact Set.image_mono ball_subset_closedBall (h x hx)
    · exact Set.image_mono ball_subset_closedBall (k x hx)
  · exact Or.inl ⟨h,k⟩
  · exact Or.inr ⟨h,k⟩
  · rw [← frontier_ball _ one_ne_zero] at hw
    obtain ⟨z,⟨x,hx,he⟩,hz⟩ := mem_closure_iff_nhds.mp hw.1 _ hg
    exfalso
    have h₀ : p x ∈ B₀ := ⟨z,ball_subset_closedBall hz,he.symm⟩
    rcases hx with (hx | hx) | hx
    · have hm := hv x hx
      rw [he,hφ.injective.mem_set_image,mem_sphere_zero_iff_norm] at hm
      exact (mem_ball_zero_iff.mp hz).ne hm
    · exact h x hx h₀
    · exact k x hx h₀

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
