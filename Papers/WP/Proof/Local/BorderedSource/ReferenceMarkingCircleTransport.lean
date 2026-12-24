import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingCompactSupport
import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding

/-! The common physical plane circle maps used in relative Jordan
straightening give the exact marked primitive word relation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Topology.PlanarJordanBridge (circleParam)
open WP.Topology.SimpleLoopPrimitive (circleDomain circleDomain_mk)

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "Q" => FilledPoint l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e (Fin.last k))
local notation "T" => {p : Q // p ≠ root}
local notation "mark" => fun (D : T ≃ₜ ℂ) (j : Fin k) => D (labelInPlane P l j)
local notation "z" => fun (D : T ≃ₜ ℂ) (x : Old) => D (oldInPlane P l x)

private theorem circleParam_period_one : Function.Periodic circleParam 1 := by
  intro t
  change AddCircle.toCircle ((t+1 : ℝ) : AddCircle (1:ℝ)) = AddCircle.toCircle (t : AddCircle (1:ℝ))
  rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]

/-- A marked relative Jordan change on the actual common physical
plane, stated on its actual endpoint quotient circles, is enough to
identify the two original periodic words in the genuine marking orbit. -/
theorem original_reference_geometric_orbit_of_marked_relative_circle_change
    (M : WP.V5.Local.WPSource.GeometricMarkingGroup P) (D : T ≃ₜ ℂ)
    (H : ℂ ≃ₜ ℂ) (hH : ∀ j, H (mark D j) = mark D j)
    (K : Set ℂ) (hK : IsCompact K) (hId : EqOn H id Kᶜ)
    (a b : Deck R.val) (p q : C(ℝ,ℍ))
    (hp : ∀ t, p (t+1) = (a : PSL2) • p t)
    (hq : ∀ t, q (t+1) = (b : PSL2) • q t)
    (f g : ClosedLoop ℂ)
    (hF : ∀ t : unitInterval, f.map t = z D (π₀ (p (t:ℝ))))
    (hG : ∀ t : unitInterval, g.map t = z D (π₀ (q (t:ℝ))))
    (ρ : LoopCircle ≃ₜ LoopCircle) (hρ : ∀ w, H (f.circleMap w) = g.circleMap (ρ w)) :
    ∃ d : M.geometricAut, pslConjugateOrInverse (d.val a) b := by
  let E := actual_reference_punctured_plane P l D
  let C := circleDomain.symm.trans (ρ.trans circleDomain)
  refine original_reference_geometric_curve_orbit_of_supported_plane_marking
    P l M D H hH K hK hId a b p q hp hq C ?_
  intro t u hu
  let w : unitInterval :=
    ⟨toIcoMod one_pos 0 u, (toIcoMod_mem_Ico' one_pos u).1, (toIcoMod_mem_Ico' one_pos u).2.le⟩
  have hCircle : circleParam (w:ℝ) = circleParam u :=
    circleParam_period_one.sub_zsmul_eq (toIcoDiv one_pos 0 u)
  have hρ' : ρ (Quot.mk loopCircleEndpoint t) = Quot.mk loopCircleEndpoint w := by
    apply circleDomain.injective
    have he : C (circleParam (t:ℝ)) = circleDomain (ρ (Quot.mk loopCircleEndpoint t)) := by
      rw [←circleDomain_mk]
      change circleDomain (ρ (circleDomain.symm (circleDomain (Quot.mk loopCircleEndpoint t)))) = _
      rw [circleDomain.symm_apply_apply]
    rw [←he,hu,circleDomain_mk,hCircle]
  have hTrace := hρ (Quot.mk loopCircleEndpoint t)
  rw [hρ'] at hTrace
  change H (f.map t) = g.map w at hTrace
  rw [hF,hG] at hTrace
  have hQP : Function.Periodic (fun s => π₀ (q s)) 1 := by
    intro s
    apply (liftHomeomorph R.val l).injective
    change projection R.val (q (s+1)) = projection R.val (q s)
    rw [hq]
    exact projection_smul R.val b _
  have hRead : π₀ (q (w:ℝ)) = π₀ (q u) := hQP.sub_zsmul_eq (toIcoDiv one_pos 0 u)
  apply E.injective
  apply Subtype.ext
  change z D (marked_plane_old_homeomorph P l D H hH (π₀ (p (t:ℝ)))) = z D (π₀ (q u))
  rw [show z D (marked_plane_old_homeomorph P l D H hH (π₀ (p (t:ℝ)))) =
    H (z D (π₀ (p (t:ℝ)))) from marked_plane_old_homeomorph_read P l D H hH _]
  exact hTrace.trans (congrArg (z D) hRead)

end WP.V5.Local.BorderedSource
