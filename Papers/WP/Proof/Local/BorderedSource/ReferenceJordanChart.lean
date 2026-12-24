import Papers.WP.Proof.Local.BorderedSource.ReferencePlanePunctures
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkedOrbit
import Papers.WP.Proof.Topology.Annulus.JordanLoopNormalization
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The actual normalized Jordan disk of a pulled-back simple marked cut. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof
open WP.Topology.PlanarJordanBridge WP.Topology.SimpleLoopPrimitive

private theorem planar_disk_of_simple_loop (f : ClosedLoop ℂ) (hf : f.Simple) :
    ∃ (D : DiskBoundedBy f) (J : ℂ ≃ₜ ℂ),
      (∀ t : unitInterval, J (f.map t) = (circleParam t.val).val) ∧
      interior (range D.map) = J ⁻¹' ball (0 : ℂ) 1 := by
  obtain ⟨A,hA⟩ := WP.Topology.PlanarJordan.extend_circle
    (sphereMap f) (sphereMap_injective f hf)
  let m : C(ClosedDisk,ℂ) := ⟨fun z => A z.val,A.continuous.comp continuous_subtype_val⟩
  have hRange : range m = A '' closedBall (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have hTrace : f.trace = A '' sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,(circleParam t.val).property,
        (hA (circleParam t.val)).trans (sphereMap_circleParam f t)⟩
    · rintro ⟨x,hx,rfl⟩
      let w : sphere (0 : ℂ) 1 := ⟨x,hx⟩
      obtain ⟨s,hs,he⟩ := circleParam_surjOn (mem_univ w)
      let t : unitInterval := ⟨s,hs⟩
      refine ⟨t,?_⟩
      rw [←sphereMap_circleParam f t]
      exact (congrArg (sphereMap f) he).trans (hA w).symm
  let D : DiskBoundedBy f := {
    map := m
    embedding := A.isEmbedding.comp IsEmbedding.subtypeVal
    circle := circleDomain
    boundary := fun z => by
      change A (circleDomain z).val = f.circleMap z
      rw [hA]
      change f.circleMap (circleDomain.symm (circleDomain z)) = _
      rw [circleDomain.symm_apply_apply]
    inner_open := by
      have h : m '' {z : ClosedDisk | dist z.val 0 < 1} = A '' ball (0 : ℂ) 1 := by
        ext z
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x.val,hx,rfl⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨⟨x,(mem_ball.mp hx).le⟩,hx,rfl⟩
      rw [h]
      exact A.isOpenMap _ isOpen_ball
    frontier_eq := by
      rw [hRange,←A.image_frontier,frontier_closedBall _ one_ne_zero,hTrace] }
  refine ⟨D,A.symm,?_,?_⟩
  · intro t
    apply A.injective
    rw [A.apply_symm_apply,hA,sphereMap_circleParam]
  · change interior (range m) = _
    rw [hRange,←A.image_interior,interior_closedBall _ one_ne_zero]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change A.symm (A x) ∈ ball (0 : ℂ) 1
      rwa [A.symm_apply_apply]
    · intro hz
      exact ⟨A.symm z,hz,A.apply_symm_apply z⟩

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "Q" => FilledPoint l.group
local notation "e₀" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e₀ (Fin.last k))
local notation "T" => {p : Q // p ≠ root}

/-- The actual pulled-back projection of the physical axis as one closed loop
in the original punctured plane. -/
def referenceAxisPlaneLoop {Γ : SurfaceGroup} (H : Old ≃ₜ OrbitSurface Γ)
    (E : T ≃ₜ ℂ) (b : PSLAxis Γ) : ClosedLoop ℂ where
  map := ⟨fun t => E (oldInPlane P l (H.symm (projection Γ (b.axis (t.val * b.period))))),
    E.continuous.comp ((continuous_oldInPlane P l).comp (H.symm.continuous.comp
      ((continuous_projection Γ).comp (b.isometry.continuous.comp
        (continuous_subtype_val.mul continuous_const)))))⟩
  closed := by
    change E (oldInPlane P l (H.symm (projection Γ (b.axis (0*b.period))))) =
      E (oldInPlane P l (H.symm (projection Γ (b.axis (1*b.period)))))
    rw [zero_mul,one_mul,←zero_add b.period,←b.translates]
    exact congrArg (fun x => E (oldInPlane P l (H.symm x)))
      (projection_smul Γ b.deck (b.axis 0)).symm

/-- Normalize the actual pulled-back simple axis and construct its actual closed
disk. Its marked finite points never lie on the real curve. -/
theorem actual_reference_axis_jordan_disk {Γ : SurfaceGroup}
    (H : Old ≃ₜ OrbitSurface Γ) (E : T ≃ₜ ℂ)
    (b : PSLAxis Γ) (hs : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period)) :
    let f := referenceAxisPlaneLoop P l H E b
    ∃ (D : DiskBoundedBy f) (J : ℂ ≃ₜ ℂ),
      (∀ t : unitInterval, (E.trans J) (oldInPlane P l (H.symm
        (projection Γ (b.axis (t.val * b.period))))) = (circleParam t.val).val) ∧
      interior (range D.map) = J ⁻¹' ball (0 : ℂ) 1 ∧
      ∀ j : Fin k, E (labelInPlane P l j) ∉ f.trace := by
  dsimp only
  let f := referenceAxisPlaneLoop P l H E b
  have hS : f.Simple := by
    intro s hS t hT he
    have hh := E.injective (show E (oldInPlane P l
        (H.symm (projection Γ (b.axis (s.val * b.period))))) = E (oldInPlane P l
        (H.symm (projection Γ (b.axis (t.val * b.period))))) from he)
    have hEq := H.symm.injective ((oldPoint_isOpenEmbedding l.group).injective
      (congrArg Subtype.val hh))
    have hMem {u : unitInterval} (h : u ∈ Ico (0 : unitInterval) 1) :
        u.val * b.period ∈ Ico (0 : ℝ) b.period := by
      refine ⟨mul_nonneg u.property.1 b.period_pos.le,?_⟩
      simpa only [one_mul] using
        (mul_lt_mul_of_pos_right (show u.val < 1 from h.2) b.period_pos)
    have hVals := hs (hMem hS) (hMem hT) hEq
    exact Subtype.ext (mul_right_cancel₀ b.period_pos.ne' hVals)
  obtain ⟨D,J,hJ,hD⟩ := planar_disk_of_simple_loop f hS
  refine ⟨D,J,hJ,hD,?_⟩
  intro i hi
  obtain ⟨t,ht⟩ := hi
  have hh : E (labelInPlane P l i) ∈ range (fun x : Old => E (oldInPlane P l x)) :=
    ⟨H.symm (projection Γ (b.axis (t.val * b.period))),ht⟩
  rw [reference_old_plane_range P l E] at hh
  exact hh (mem_range_self i)

end WP.V5.Local.BorderedSource
