import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginNearestLeafArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginNearestLeafReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSmallAngleLimit

/-! The actual original full-area point reaches its specified Borel leaf representative. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups unitInterval Topology ENNReal ProbabilityTheory

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw WPQStarClassCoupling
open WP.V5.Brownian WP.V5.Brownian.Classical.ConditionalTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel WP.V5.Task2.CriticalMoving.Joint

def originalLeafClockTime (F : ClassicalFiniteGeometrySource)
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ) (p : StrictFiniteTree 0 × ℍ) : I :=
  developedContourTime (finiteOriginIndexedContourAbscissa f p.1)
    (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re

theorem measurable_originalLeafClockTime (F : ClassicalFiniteGeometrySource)
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (hf : Measurable (fun p : StrictFiniteTree 0 × ContourCornerTag => f p.1 p.2)) :
    Measurable (originalLeafClockTime F f) :=
  measurable_finiteOriginContourTime F (finiteOriginIndexedContourAbscissa f)
    (fun t => (finiteOriginIndexedContourAbscissa_strictMono f t).monotone)
    (measurable_finiteOriginIndexedContourAbscissa hf)

def originalClippedWindowError (n : ℕ) : ℝ :=
  (2*(originalContourBranchCutoff n:ℝ)+6)*(2*Real.log (Real.pi/originalContourAngleCutoff n))+1

theorem finiteOrigin_nearest_representative_ae (F : ClassicalFiniteGeometrySource)
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (hZero : f t none = 0)
    (hRows : let D := (finiteContourOppositeVisits t.val).length
      let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
      ∃ _ : (i : Fin D) → FiniteOriginIndexedRedVisit t (F.realize t)
          (finiteOppositeVisitAt t.val i) (x i.val) (x (i.val+1)), x D = 1)
    (hAngle : t.val ∉ originalContourSmallAngleEvent (originalContourAngleCutoff t.val.1.numLeaves))
    (hBranch : maxExtremeBranchLength (decode t.val.1 t.val.2) ≤ originalContourBranchCutoff t.val.1.numLeaves) :
    let n := t.val.1.numLeaves
    let G := (finiteCofiniteGroup F t).val
    let times := actualOppositeContourLeafTimes n t
    ∀ᵐ z ∂fullAreaUpstairsKernel (finiteCofiniteGroup F t),
      let r := nearestLeafTime times (originalLeafClockTime F f (t,z))
      orbitDistance G z (actualFiniteContourLeaf n t (unitInterval.symm r)) ≤
        2*finiteOriginVerticalDepth F t z + finiteOriginUnitCuspDepth F t z + originalClippedWindowError n := by
  intro n G times
  obtain ⟨row,hPeriod⟩ := hRows
  have hG := finiteOrigin_actual_fullArea_nearest_leaf_distance_of_open_windows F f t hN
    hZero (originalContourAngleCutoff n) (originalContourAngleCutoff_pos n)
    (actual_vertexAngles_ge_of_not_small _ t hAngle) hPeriod
    (fun j => ⟨(row j).parent,(row j).child,(row j).deck,(row j).parent_eq,(row j).child_eq,
      (row j).adjacent,(row j).occupied⟩)
  let R := F.realize t
  let _ : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group
  have hH : (maxExtremeBranchLength (decode t.val.1 t.val.2):ℝ) ≤ originalContourBranchCutoff n :=
    Nat.cast_le.mpr hBranch
  have hLog : 0 ≤ 2*Real.log (Real.pi/originalContourAngleCutoff n) := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    rw [le_div_iff₀ (originalContourAngleCutoff_pos n),one_mul,originalContourAngleCutoff]
    have hBase : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact div_le_self Real.pi_pos.le (one_le_pow₀ hBase)
  have hLe := mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ 2)) 6) hLog
  filter_upwards [hG] with z hz
  let s := originalLeafClockTime F f (t,z)
  let r := nearestLeafTime times s
  let a := finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t (nearestLeafIndex times s))
  change orbitDistance G z (actualFiniteContourLeaf n t (unitInterval.symm r)) ≤ _
  have he : actualFiniteContourLeaf n t (unitInterval.symm r) = a :=
    actualFiniteContourLeaf_of_opposite_nearestLeafTime n t s
  calc
    _ = dist (π z) (π a) := by rw [he]; exact (WP.V5.Task2.CriticalMoving.Joint.lift_distance G R.cusps.lift (π z) (π a)).symm
    _ ≤ _ := hz.trans (by dsimp only [originalClippedWindowError]; linarith only [hLe])

theorem finiteOrigin_nearest_representative_ae_at_size (F : ClassicalFiniteGeometrySource)
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) (n : ℕ) (hSize : t.val.1.numLeaves = n)
    (hN : 2 ≤ t.val.1.numLeaves) (hZero : f t none = 0)
    (hRows : let D := (finiteContourOppositeVisits t.val).length
      let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
      ∃ _ : (i : Fin D) → FiniteOriginIndexedRedVisit t (F.realize t)
          (finiteOppositeVisitAt t.val i) (x i.val) (x (i.val+1)), x D = 1)
    (hAngle : t.val ∉ originalContourSmallAngleEvent (originalContourAngleCutoff n))
    (hBranch : maxExtremeBranchLength (decode t.val.1 t.val.2) ≤ originalContourBranchCutoff n) :
    let G := (finiteCofiniteGroup F t).val
    let times := actualOppositeContourLeafTimes n t
    ∀ᵐ z ∂fullAreaUpstairsKernel (finiteCofiniteGroup F t),
      let r := nearestLeafTime times (originalLeafClockTime F f (t,z))
      orbitDistance G z (actualFiniteContourLeaf n t (unitInterval.symm r)) ≤
        2*finiteOriginVerticalDepth F t z + finiteOriginUnitCuspDepth F t z + originalClippedWindowError n := by
  subst n
  exact finiteOrigin_nearest_representative_ae F f t hN hZero hRows hAngle hBranch

end WP.V5.Brownian.BC
