import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLiftedFanPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDualConnectivity

/-! A genuine physical side has a unique opposite triangle. Two candidate
triangles on the same side would have overlapping physical interiors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

private theorem actual_origin_chord_orient_continuous (a b : ℂ) : Continuous (orient a b) := by
  unfold orient cross
  fun_prop

private theorem actual_origin_same_side_triangles_overlap (a b c d : ℂ)
    (hC : 0 < orient a b c) (hD : 0 < orient a b d) :
    (interior (convexHull ℝ ({a,b,c} : Set ℂ)) ∩
      interior (convexHull ℝ ({a,b,d} : Set ℂ))).Nonempty := by
  let q : ℂ := (1/2 : ℝ) • a + (1/2 : ℝ) • b
  have hMid : (1/2 : ℝ)+(1/2 : ℝ)=1 := by norm_num
  have hQ : orient a b q = 0 := by
    dsimp only [q]
    rw [orient_combo _ _ _ _ _ _ hMid,orient_self_left,orient_self_right]
    ring
  have hOther (z : ℂ) (hz : 0 < orient a b z) : 0 < orient b z q ∧ 0 < orient z a q := by
    have hB : 0 < orient b z a := (orient_cyclic a b z) ▸ hz
    have hA : 0 < orient z a b := (orient_cyclic z a b).symm ▸ hz
    dsimp only [q]
    simp only [orient_combo _ _ _ _ _ _ hMid,orient_self_left,orient_self_right,
      mul_zero,add_zero,zero_add]
    exact ⟨mul_pos (by norm_num) hB,mul_pos (by norm_num) hA⟩
  let U := {z : ℂ | 0 < orient b c z ∧ 0 < orient c a z ∧ 0 < orient b d z ∧ 0 < orient d a z}
  have hU : IsOpen U := (isOpen_lt continuous_const (actual_origin_chord_orient_continuous b c)).inter
    ((isOpen_lt continuous_const (actual_origin_chord_orient_continuous c a)).inter
      ((isOpen_lt continuous_const (actual_origin_chord_orient_continuous b d)).inter
        (isOpen_lt continuous_const (actual_origin_chord_orient_continuous d a))))
  let F (t : ℝ) : ℂ := t • c + (1-t) • q
  have hF : Continuous F := by unfold F; fun_prop
  have hF0 : F 0 = q := by simp [F]
  have hMem : (0 : ℝ) ∈ F ⁻¹' U := by
    change F 0 ∈ U
    rw [hF0]
    exact ⟨(hOther c hC).1,(hOther c hC).2,(hOther d hD).1,(hOther d hD).2⟩
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp (hU.preimage hF) 0 hMem
  let t := ε/2
  have ht : 0 < t := div_pos hε (by norm_num)
  have hSmall : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
    dsimp only [t]
    linarith only [hε]
  have hFIn : F t ∈ U := hB hSmall
  have hPos : 0 < orient a b (F t) := by
    dsimp only [F]
    rw [orient_combo _ _ _ _ _ _ (by ring),hQ,mul_zero,add_zero]
    exact mul_pos ht hC
  refine ⟨F t,?_ ,?_⟩
  · exact mem_interior_iff_mem_nhds.mpr
      (actual_ideal_triangle_mem_nhds_of_strict_sides a b c (F t) hC hPos hFIn.1 hFIn.2.1)
  · exact mem_interior_iff_mem_nhds.mpr
      (actual_ideal_triangle_mem_nhds_of_strict_sides a b d (F t) hD hPos hFIn.2.2.1 hFIn.2.2.2)

/-- Each specified oriented actual edge is paired to exactly one original
physical triangle across its true Klein side. -/
theorem actual_origin_lifted_fan_side_paired_unique {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) (i : Fin n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area S.lift.group univ ≠ ⊤)
    (t : ActualOriginLiftedFanCell S i) (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hPos : 0 < orient a b c)
    (hT : actualOriginLiftedFanTriangle S i t = convexHull ℝ ({a,b,c} : Set ℂ)) :
    ∃! u : ActualOriginLiftedFanCell S i, ∃ d : ℂ,
      actualOriginLiftedFanTriangle S i u = convexHull ℝ ({b,a,d} : Set ℂ) ∧ 0 < orient b a d := by
  obtain ⟨u,d,hU,hD⟩ := actual_origin_lifted_fan_side_paired S i hf t a b c ha hb hPos hT
  refine ⟨u,⟨d,hU,hD⟩,fun v ⟨e,hV,hE⟩ => ?_⟩
  by_contra hNe
  obtain ⟨q,hqU,hqV⟩ := actual_origin_same_side_triangles_overlap b a d e hD hE
  exact Set.disjoint_left.mp (actual_origin_lifted_fan_interiors_pairwise S i hNe) (hV.symm ▸ hqV)
    (hU.symm ▸ hqU)

end WP.V5.Brownian.BC
