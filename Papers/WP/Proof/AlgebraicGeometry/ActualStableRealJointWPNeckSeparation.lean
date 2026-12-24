import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianMonodromy

/-! A round separating circle in an open disk of a surface of any genus. -/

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


omit [T2Space M] in
include hr in
theorem read_axis_all (t : ℝ) :
    p (a.axis (t * a.period)) = φ (ρ (circleParam t)) := by
  have hp : Function.Periodic (fun x : ℝ => p (a.axis (x * a.period))) 1 := by
    intro x
    dsimp only [Function.comp_apply]
    rw [add_mul,one_mul,← a.translates,projection_deck]
  let u := toIcoMod zero_lt_one 0 t
  have hu : u ∈ I := Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one t)
  have hf : p (a.axis (u * a.period)) = p (a.axis (t * a.period)) :=
    hp.sub_zsmul_eq (toIcoDiv zero_lt_one 0 t)
  have he : circleParam u = circleParam t :=
    param_period.sub_zsmul_eq (toIcoDiv zero_lt_one 0 t)
  rw [← hf,← he]
  exact hr ⟨u,hu⟩

omit [T2Space M] in
theorem read_eq {x y : ℍ} (h : p x = p y) :
    ∃ d : Deck R.val, (d : PSL2) • x = y := by
  let : DiscreteTopology (L₀).group := discreteLinear R.val
  let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  have hp : WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀ x =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀ y :=
    (oldPoint_isOpenEmbedding Δ₀).injective (E.injective h)
  apply (projection_eq_iff R.val x y).mp
  exact congrArg (liftHomeomorph R.val L₀) hp

include hr hφ in
theorem component_side (c : CutComponent a) :
    (∀ z ∈ componentRegion a c, p z ∈ A₀) ∨
    (∀ z ∈ componentRegion a c, p z ∉ B₀) := by
  have hp : Continuous p := E.continuous.comp (projection_local R).continuous
  have hc : IsClosed (B₀) := ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  apply (side_connected c).subset_or_subset
    ((hφ.isOpenMap _ isOpen_ball).preimage hp) (hc.isOpen_compl.preimage hp)
  · exact Set.disjoint_left.mpr fun _ h h' =>
      h' (Set.image_mono ball_subset_closedBall h)
  intro z hz
  by_cases h : p z ∈ B₀
  · left
    obtain ⟨w,hw,he⟩ := h
    rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with hl|hl
    · exact ⟨w,mem_ball_zero_iff.mpr hl,he⟩
    let u : Circle := ⟨w,mem_sphere_zero_iff_norm.mpr hl⟩
    obtain ⟨t,-,ht⟩ := circleParam_surjOn (mem_univ (ρ.symm u))
    have hx := read_axis_all E φ ρ hr t
    rw [ht,ρ.apply_symm_apply] at hx
    obtain ⟨d,hd⟩ := read_eq E (hx.trans he)
    obtain ⟨x,_,rfl⟩ := hz
    exact (x.property (mem_iUnion.mpr ⟨d,_,⟨_,rfl⟩,hd⟩)).elim
  exact Or.inr h

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
