import Papers.WP.Proof.Topology.Clutching.PuncturedLoopClassification
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses
import Papers.WP.Proof.Topology.PlanarJordanBridge

/-! Winding of literal closed loops with moving basepoint, evaluated on the
same reference circles used to separate the puncture labels. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace WP.Topology.FreePuncturedWinding

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive (mapLoop)
open WP.ComplexPhaseHomotopy WP.CircleLift
open WP.Topology.PlanarJordanBridge

def phaseAtOne (f : ClosedLoop PuncturedComplex) : Path (1 : Circle) 1 where
  toFun t := radialProjection (f.map t) / radialProjection (f.map 0)
  continuous_toFun := (radialProjection.continuous.comp f.map.continuous).div' continuous_const
  source' := div_self' _
  target' := by rw [←f.closed]; exact div_self' _

/-- Actual covering winding, with the initial complex phase divided out. -/
def closedWinding (f : ClosedLoop PuncturedComplex) : ℤ := winding (phaseAtOne f)

/-- A free homotopy through closed loops descends to a based homotopy of
normalized circle phases. No constancy of the original basepoints is needed. -/
theorem closedWinding_eq_of_freelyHomotopic {f g : ClosedLoop PuncturedComplex}
    (h : f.FreelyHomotopic g) : closedWinding f = closedWinding g := by
  obtain ⟨H⟩ := h
  apply winding_homotopic
  refine ⟨{
    toFun := fun p : I × I => radialProjection (H p) / radialProjection (H (p.1,0))
    continuous_toFun := (radialProjection.continuous.comp H.continuous).div'
      (radialProjection.continuous.comp (H.continuous.comp (continuous_fst.prodMk continuous_const)))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    change radialProjection (H (0,t)) / radialProjection (H (0,0)) = _
    rw [H.apply_zero,H.apply_zero]
    rfl
  · intro t
    change radialProjection (H (1,t)) / radialProjection (H (1,0)) = _
    rw [H.apply_one,H.apply_one]
    rfl
  · intro s t ht
    rcases ht with ht | ht
    · subst t
      change radialProjection (H (s,0)) / radialProjection (H (s,0)) = (phaseAtOne f) 0
      exact (div_self' _).trans (phaseAtOne f).source.symm
    · have he : t = 1 := ht
      subst t
      change radialProjection (H (s,1)) / radialProjection (H (s,0)) = (phaseAtOne f) 1
      have hLoop : H (s,0) = H (s,1) := H.prop s
      rw [←hLoop]
      exact (div_self' _).trans (phaseAtOne f).target.symm

/-- Postcomposing an actual free homotopy preserves its loop condition. -/
theorem mapLoop_freelyHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : C(X,Y)) {f g : ClosedLoop X} (h : f.FreelyHomotopic g) :
    (mapLoop A f).FreelyHomotopic (mapLoop A g) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun p => A (H p)
    continuous_toFun := A.continuous.comp H.continuous
    map_zero_left := fun t => congrArg A (H.apply_zero t)
    map_one_left := fun t => congrArg A (H.apply_one t)
    prop' := fun s => congrArg A (H.prop s) }⟩

/-- A loop contained in an explicit zero-free convex set has winding zero. -/
theorem closedWinding_eq_zero_of_convex (f : ClosedLoop PuncturedComplex)
    (D : Set ℂ) (hD : Convex ℝ D) (h0 : (0 : ℂ) ∉ D) (hf : ∀ t, (f.map t).val ∈ D) :
    closedWinding f = 0 := by
  let p := f.map 0
  let z (a : I × I) : ℂ := (1-(a.1:ℝ)) • (f.map a.2).val + (a.1:ℝ) • p.val
  have hz (a : I × I) : z a ≠ 0 := by
    have hm : z a ∈ D := hD (hf a.2) (hf 0) (sub_nonneg.mpr a.1.property.2)
      a.1.property.1 (by ring)
    intro he
    exact h0 (he ▸ hm)
  let g : ClosedLoop PuncturedComplex := ⟨ContinuousMap.const _ p,rfl⟩
  have hh : f.FreelyHomotopic g := by
    refine ⟨{
      toFun := fun a => ⟨z a,hz a⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · apply Continuous.subtype_mk
      unfold z
      fun_prop
    · intro t
      apply Subtype.ext
      change z (0,t) = _
      simp [z]
    · intro t
      apply Subtype.ext
      change z (1,t) = p.val
      simp [z]
    · intro s
      apply Subtype.ext
      change z (s,0) = z (s,1)
      dsimp only [z]
      rw [f.closed]
  rw [closedWinding_eq_of_freelyHomotopic hh]
  have h : phaseAtOne g = Path.refl 1 := by
    apply Path.ext
    funext t
    exact div_self' _
  rw [closedWinding,h,winding_refl]

private theorem circleParam_eq_turnLoop (t : I) : circleParam (t:ℝ) = turnLoop 1 t := by
  unfold circleParam turnLoop
  rw [AddCircle.toCircle_apply_mk]
  norm_num
  rfl

/-- Winding around a disk mark. The denominator can be constant, or a
second mark strictly outside the unit disk, using the same formula. -/
theorem closedWinding_eq_one_of_circle_fraction (f : ClosedLoop PuncturedComplex)
    (a v w : ℂ) (ha : ‖a‖ < 1) (hv : ‖v‖ < ‖w‖)
    (hf : ∀ t, (f.map t).val = ((circleParam (t:ℝ)).val - a) / (v*(circleParam (t:ℝ)).val+w)) :
    closedWinding f = 1 := by
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg _) hv))
  let z (t : I) := (circleParam (t:ℝ)).val
  have hZ (t : I) : ‖z t‖ = 1 := by
    simpa only [z,Metric.mem_sphere,dist_zero_right] using (circleParam (t:ℝ)).property
  let s (u : I) : ℝ := 1 - u.val
  have hAbs (u : I) : |s u| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr u.property.2)]
    linarith [u.property.1]
  have hA (u t : I) : z t - (s u : ℂ)*a ≠ 0 := by
    intro he
    have h' : ‖(s u : ℂ)*a‖ ≤ ‖a‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hAbs u)
    have hm := congrArg norm (sub_eq_zero.mp he)
    rw [hZ] at hm
    linarith
  have hV (u t : I) : (s u : ℂ)*v*z t+w ≠ 0 := by
    intro he
    have h' : ‖(s u : ℂ)*v*z t‖ ≤ ‖v‖ := by
      rw [norm_mul,norm_mul,hZ,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hAbs u)
    have hm := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg] at hm
    linarith
  let g : ClosedLoop PuncturedComplex := {
    map := ⟨fun t => ⟨z t / w, div_ne_zero (norm_ne_zero_iff.mp (by rw [hZ]; norm_num)) hw⟩,
      ((continuous_subtype_val.comp (continuous_circleParam.comp continuous_subtype_val)).div_const w).subtype_mk _⟩
    closed := by apply Subtype.ext;dsimp [z]; rw [circleParam_closes] }
  have h : f.FreelyHomotopic g := by
    refine ⟨{
      toFun := fun p => ⟨(z p.2-(s p.1 : ℂ)*a)/((s p.1 : ℂ)*v*z p.2+w),
        div_ne_zero (hA p.1 p.2) (hV p.1 p.2)⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · apply Continuous.subtype_mk
      have hz : Continuous z := continuous_subtype_val.comp (continuous_circleParam.comp continuous_subtype_val)
      have hu : Continuous s := continuous_const.sub continuous_subtype_val
      have hNum : Continuous (fun p : I × I => z p.2 - (s p.1 : ℂ)*a) := by fun_prop
      have hDen : Continuous (fun p : I × I => (s p.1 : ℂ)*v*z p.2+w) := by fun_prop
      exact hNum.div hDen (fun p => hV p.1 p.2)
    · intro t
      apply Subtype.ext
      simpa [s,z] using (hf t).symm
    · intro t
      apply Subtype.ext
      change _ = z t / w
      simp [s]
    · intro t
      apply Subtype.ext
      change (z 0-(s t : ℂ)*a)/((s t : ℂ)*v*z 0+w) =
        (z 1-(s t : ℂ)*a)/((s t : ℂ)*v*z 1+w)
      have hz01 : z 0 = z 1 := congrArg Subtype.val circleParam_closes
      rw [hz01]
  rw [closedWinding_eq_of_freelyHomotopic h]
  have hG : phaseAtOne g = turnLoop 1 := by
    apply Path.ext
    funext t
    have ht : z t = (turnLoop 1 t : ℂ) := congrArg Subtype.val (circleParam_eq_turnLoop t)
    have hzero : z 0 = (1 : ℂ) := by
      rw [show z 0 = (turnLoop 1 0 : ℂ) from congrArg Subtype.val (circleParam_eq_turnLoop 0),Path.source]
      rfl
    have hn (u : I) : z u ≠ 0 := norm_ne_zero_iff.mp (by rw [hZ]; norm_num)
    change phase (z t/w) (div_ne_zero (hn t) hw) /
      phase (z 0/w) (div_ne_zero (hn 0) hw) = _
    rw [phase_div _ _ (hn t) hw,phase_div _ _ (hn 0) hw]
    have ht' : phase (z t) (norm_ne_zero_iff.mp (by rw [hZ]; norm_num)) = turnLoop 1 t := by
      simp only [ht,phase_of_circle]
    have h0' : phase (z 0) (hn 0) = 1 := by
      simpa only [hzero,Circle.coe_one] using (phase_of_circle (1:Circle))
    rw [ht',h0',one_div,div_inv_eq_mul,div_mul_cancel]
  rw [closedWinding,hG,winding_turnLoop]

end WP.Topology.FreePuncturedWinding
