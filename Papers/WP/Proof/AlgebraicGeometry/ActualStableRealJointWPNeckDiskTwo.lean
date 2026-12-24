import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskFrame

/-! A simple pants cuff in a two-label disk encloses both labels. -/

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

variable {A : ℂ ≃ₜ ℂ}
    (hA : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
      φ (A (circleParam u.val)))


variable (hnc : ∀ c ∈ ({s.left, s.right} : Set (CutComponent a)),
    ∃ w ∈ componentStabilizer a c, ¬ Commute a.deck w)

include hA hφ hnc in
theorem inside_of_pair {x y : ℂ} (hx : φ x ∉ range p) (hy : φ y ∉ range p)
    (hxy : x ≠ y) (hpair : ∀ z, φ z ∉ range p → z = x ∨ z = y) : ‖A.symm x‖ < 1 := by
  by_contra hn
  obtain ⟨b,hb,hb',hb'',hb₀⟩ : ∃ b : ℂ, ‖b‖ ≠ 1 ∧ (2 : ℂ) ≠ b ∧
      (‖A.symm y‖ < 1 ↔ ‖b‖ < 1) ∧ (‖b‖ ≤ 1 → b = 0) := by
    by_cases h : ‖A.symm y‖ < 1
    · exact ⟨0,by norm_num,by norm_num,by simp [h],fun _ => rfl⟩
    exact ⟨-2,by norm_num,by norm_num,by norm_num [h],by norm_num⟩
  obtain ⟨H,_,r,_,_,hr,hx',hy'⟩ := frame E φ hA hx hy hxy (by norm_num) hb hb'
    (by norm_num [hn]) hb''
  let θ := φ ∘ H.symm
  have ht : _root_.Topology.IsOpenEmbedding θ := hφ.comp H.symm.isOpenEmbedding
  have hθ (u) (hu : 0 < ‖u‖) (hu' : ‖u‖ ≤ 1) : θ u ∈ range p := by
    by_contra h
    rcases hpair _ h with he|he
    · have hv := hx'.self_of_nhds
      rw [sub_self,add_zero] at hv
      have hu₂ : u = (2 : ℂ) := (H.apply_symm_apply _).symm.trans ((congrArg H he).trans hv)
      norm_num [hu₂] at hu'
    have hv := hy'.self_of_nhds
    rw [sub_self,add_zero] at hv
    have hu₀ : u = b := (H.apply_symm_apply _).symm.trans ((congrArg H he).trans hv)
    subst u
    exact (norm_pos_iff.mp hu) (hb₀ hu')
  rcases opposite E s θ ht r hr with hh|hh
  · obtain ⟨w,hw,hc⟩ := hnc s.left (by simp)
    exact hc (central_side E θ ht r hr s.left s.leftFrontier hh.1 hθ w hw)
  obtain ⟨w,hw,hc⟩ := hnc s.right (by simp)
  exact hc (central_side E θ ht r hr s.right s.rightFrontier hh.2 hθ w hw)

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
