import Papers.WP.Proof.Geometry.ActualFinitePairedDiskPresentation
import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding
import Mathlib.Topology.TietzeExtension

/-! Circle maps with prescribed integral degrees on the original sides of a
standard paired disk. -/

noncomputable section

open Set Metric unitInterval

namespace WP.Topology.StandardPolygonDisk

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive WP.Topology.PlanarJordanBridge

private def liftPhase {n : ℕ} (c : Fin n → ℤ) (x : ℝ) : ℝ :=
  ∑ j : Fin n, (c j : ℝ) * min 1 (max 0 ((n : ℝ) * x - j.val))

private theorem continuous_liftPhase {n : ℕ} (c : Fin n → ℤ) : Continuous (liftPhase c) := by
  unfold liftPhase
  fun_prop

private theorem liftPhase_zero {n : ℕ} (c : Fin n → ℤ) : liftPhase c 0 = 0 := by
  unfold liftPhase
  apply Finset.sum_eq_zero
  intro j _
  have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  rw [mul_zero,zero_sub,max_eq_left (neg_nonpos.mpr hj),min_eq_right (by norm_num),mul_zero]

private theorem liftPhase_one {n : ℕ} (c : Fin n → ℤ) : liftPhase c 1 = ∑ j, (c j : ℝ) := by
  unfold liftPhase
  apply Finset.sum_congr rfl
  intro j _
  have h : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  rw [mul_one,max_eq_right (by linarith),min_eq_left (by linarith),mul_one]

private def phaseOffset {n : ℕ} (c : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j : Fin n, if j < i then c j else 0

private theorem liftPhase_segment {n : ℕ} (c : Fin n → ℤ) (i : Fin n) (t : I) :
    liftPhase c ((i.val + (t : ℝ)) / (n : ℝ)) = (phaseOffset c i : ℝ) + (c i : ℝ) * t.val := by
  classical
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hSingle : (∑ j : Fin n, if j = i then (c j : ℝ) * t.val else 0) =
      (c i : ℝ) * t.val := by simp
  rw [liftPhase,phaseOffset,Int.cast_sum,←hSingle,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hN : (n : ℝ) * ((i.val + (t : ℝ)) / (n : ℝ)) - j.val =
      (i.val : ℝ) + t.val - j.val := by field_simp
  rw [hN]
  rcases lt_trichotomy j i with hj | rfl | hj
  · have hIJ : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hj
    have hv : (1 : ℝ) ≤ i.val + t.val - j.val := by linarith [t.property.1]
    rw [max_eq_right (zero_le_one.trans hv),min_eq_left hv,mul_one,ite_eq_left hj,
      ite_eq_right (ne_of_lt hj),add_zero]
  · simp only [lt_irrefl,ite_false,ite_eq_left,Int.cast_zero,zero_add]
    rw [add_sub_cancel_left,max_eq_right t.property.1,min_eq_right t.property.2]
  · have hIJ : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hj
    have hv : (i.val : ℝ) + t.val - j.val ≤ 0 := by linarith [t.property.2]
    rw [max_eq_left hv,min_eq_right (by norm_num),mul_zero,ite_eq_right (not_lt_of_gt hj),
      ite_eq_right (ne_of_gt hj),Int.cast_zero,add_zero]

private theorem integer_coe_circle_eq_zero (z : ℤ) : (((z : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [← zsmul_one,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]

/-- Attach a circle map to the actual polygon quotient. On each original
free side the map has the prescribed winding integer. Paired edges with
zero winding agree exactly, so the real boundary extension descends. -/
theorem pairedDisk_exists_prescribed_side_circle_map
    (n : ℕ) (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (c : Fin n → ℤ)
    (hSum : ∑ i, c i = 0) (hPair : ∀ i ∈ S, c (τ i) = -c i) :
    ∃ F : C(PairedDisk n S τ, AddCircle (1 : ℝ)), ∀ i t,
      F (Quot.mk (pairedDiskRelation n S τ) (standardDiskArc n i t)) =
        (((c i : ℝ) * t.val : ℝ) : AddCircle (1 : ℝ)) := by
  let f : ClosedLoop ℝ := ⟨⟨fun t => liftPhase c t.val,
    (continuous_liftPhase c).comp continuous_subtype_val⟩,by
      change liftPhase c 0 = liftPhase c 1
      rw [liftPhase_zero,liftPhase_one,←Int.cast_sum,hSum,Int.cast_zero]⟩
  let D := closedBall (0 : ℂ) 1
  let E := sphere (0 : ℂ) 1
  let e : E → D := fun z => ⟨z.val,sphere_subset_closedBall z.property⟩
  have hEC : Continuous e := continuous_subtype_val.subtype_mk _
  have hEI : Function.Injective e := fun _ _ hz => Subtype.ext (congrArg (fun z : D => z.val) hz)
  let : Nonempty E := ⟨circleParam 0⟩
  obtain ⟨L,hL⟩ := (sphereMap f).exists_extension' (hEC.isClosedEmbedding hEI)
  let φ : D → AddCircle (1 : ℝ) := fun w => ↑(L w)
  have hφ : Continuous φ := (AddCircle.continuous_mk' (1 : ℝ)).comp L.continuous
  have hφArc (i : Fin n) (t : I) :
      φ (standardDiskArc n i t) = (((c i : ℝ) * t.val : ℝ) : AddCircle (1 : ℝ)) := by
    let s : ℝ := (i.val + t.val) / (n : ℝ)
    have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) hn.le,
      (div_le_one hn).mpr (by linarith [t.property.2])⟩
    let u : I := ⟨s,hs⟩
    have hu : standardDiskArc n i t = e (circleParam u.val) := by
      apply Subtype.ext
      change (AddCircle.homeomorphCircle one_ne_zero
        (WP.Topology.FiniteCyclicInterval.segmentMap n (i,t))).val = (circleParam u.val).val
      rw [AddCircle.homeomorphCircle_apply]
      rfl
    rw [hu]
    change ((L (e (circleParam u.val)) : ℝ) : AddCircle (1 : ℝ)) = _
    have hEval := congrFun hL (circleParam u.val)
    change L (e (circleParam u.val)) = sphereMap f (circleParam u.val) at hEval
    rw [hEval,sphereMap_circleParam]
    change ((liftPhase c s : ℝ) : AddCircle (1 : ℝ)) = _
    rw [liftPhase_segment,AddCircle.coe_add,integer_coe_circle_eq_zero,zero_add]
  have hRel (x y : D) (h : pairedDiskRelation n S τ x y) : φ x = φ y := by
    obtain ⟨i,hi,t,rfl,rfl⟩ := h
    rw [hφArc,hφArc,hPair i hi,Int.cast_neg,unitInterval.coe_symm_eq]
    have hEq : -(c i : ℝ) * (1 - t.val) = (c i : ℝ) * t.val + ((-c i : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hEq,AddCircle.coe_add,integer_coe_circle_eq_zero,add_zero]
  let F : C(PairedDisk n S τ, AddCircle (1 : ℝ)) := ⟨Quot.lift φ hRel,
    continuous_quot_lift _ hφ⟩
  exact ⟨F,hφArc⟩

end WP.Topology.StandardPolygonDisk
