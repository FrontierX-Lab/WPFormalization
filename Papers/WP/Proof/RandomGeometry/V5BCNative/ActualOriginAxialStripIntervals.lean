import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialFiniteSideEvents

/-! Consecutive original crossing times bound an interval in one
literal physical tile of the actual cuff lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

private theorem actual_origin_axial_cyclic_triangle
    (t : ActualOriginLiftedFanCell S i) (k : Fin 3) :
    let v := actualOriginLiftedFanVertex S i t
    0 < orient (v k) (v (k+1)) (v (k+2)) ∧
      actualOriginLiftedFanTriangle S i t = convexHull ℝ {v k,v (k+1),v (k+2)} := by
  let v := actualOriginLiftedFanVertex S i t
  have h := (actual_origin_lifted_fan_vertex_geometry S i t).2
  have hT : actualOriginLiftedFanTriangle S i t = convexHull ℝ {v 0,v 1,v 2} := rfl
  have hRotate (a b c : ℂ) : ({a,b,c} : Set ℂ) = {b,c,a} := by
    ext q
    simp [or_comm,or_left_comm]
  fin_cases k
  · exact ⟨h,hT⟩
  · exact ⟨(orient_cyclic (v 0) (v 1) (v 2)) ▸ h,
      hT.trans (congrArg (convexHull ℝ) (hRotate _ _ _))⟩
  · exact ⟨(orient_cyclic (v 2) (v 0) (v 1)).symm ▸ h,
      hT.trans (congrArg (convexHull ℝ) ((hRotate _ _ _).trans (hRotate (v 1) (v 2) (v 0))))⟩

/-- At a finite physical cuff point away from every original side, a
closed tile containing the point contains it in its genuine interior. -/
theorem actual_origin_axial_not_crossing_mem_interior
    (B : SL(2, ℝ)) (r : ℝ) (t : ActualOriginLiftedFanCell S i)
    (ht : klein (B • axis r) ∈ actualOriginLiftedFanTriangle S i t)
    (hNo : ∀ s : ActualOriginLiftedDirectedSide S i, ¬ActualOriginAxialSideCrosses S i B s r) :
    klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i t) := by
  let q := klein (B • axis r)
  let v := actualOriginLiftedFanVertex S i t
  have hV := (actual_origin_lifted_fan_vertex_geometry S i t).1
  have hPos (k : Fin 3) : 0 < orient (v k) (v (k+1)) q := by
    obtain ⟨hABC,hT⟩ := actual_origin_axial_cyclic_triangle S i t k
    have hq : q ∈ convexHull ℝ ({v k,v (k+1),v (k+2)} : Set ℂ) := hT ▸ ht
    have hNonneg : 0 ≤ orient (v k) (v (k+1)) q := by
      apply convexHull_orient_nonneg _ _ _ _ q hq
      rintro _ (rfl | rfl | rfl)
      · rw [orient_self_left]
      · rw [orient_self_right]
      · exact hABC.le
    apply lt_of_le_of_ne hNonneg
    intro he
    exact hNo (t,k) (actual_ideal_triangle_side_in_open_chord _ _ _ q
      (hV k) (hV (k+1)) (klein_norm_lt_one _) hABC hq he.symm)
  obtain ⟨hOri,hCov⟩ := actual_origin_axial_cyclic_triangle S i t 0
  rw [hCov,ideal_triangle_interior_iff_chord_signs _ _ _ _ hOri]
  exact ⟨hPos 0,hPos 1,hPos 2⟩

/-- Any nonempty cuff interval with no actual crossing lies entirely
inside exactly one original lifted triangle. -/
theorem actual_origin_axial_strip_open_interval_unique_cell
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (B : SL(2, ℝ)) (a b : ℝ) (hab : a < b)
    (hNo : ∀ r ∈ Ioo a b, ∀ s : ActualOriginLiftedDirectedSide S i,
      ¬ActualOriginAxialSideCrosses S i B s r) :
    ∃! t : ActualOriginLiftedFanCell S i, ∀ r ∈ Ioo a b,
      klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i t) := by
  let f (r : ℝ) := klein (B • axis r)
  let U (t : ActualOriginLiftedFanCell S i) := f ⁻¹' interior (actualOriginLiftedFanTriangle S i t)
  have hfC : Continuous f := continuous_klein.comp
    ((isometry_smul ℍ B).continuous.comp isometry_axis.continuous)
  have hU (t : ActualOriginLiftedFanCell S i) : IsOpen (U t) := isOpen_interior.preimage hfC
  have hCover (r : ℝ) (hr : r ∈ Ioo a b) : ∃ t, r ∈ U t := by
    obtain ⟨t,ht⟩ := mem_iUnion.mp (actual_origin_lifted_fan_cover S i hf
      (by simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one (B • axis r)))
    exact ⟨t,actual_origin_axial_not_crossing_mem_interior S i B r t ht (hNo r hr)⟩
  obtain ⟨r,hr⟩ := exists_between hab
  obtain ⟨t,ht⟩ := hCover r hr
  let V := ⋃ w, ⋃ (_ : w ≠ t), U w
  have hV : IsOpen V := isOpen_iUnion (fun w => isOpen_iUnion fun _ => hU w)
  have hD : Disjoint (U t) V := by
    apply Set.disjoint_left.mpr
    intro x hx hVx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hVx
    obtain ⟨hne,hwx⟩ := mem_iUnion.mp hw
    exact Set.disjoint_left.mp (actual_origin_lifted_fan_interiors_pairwise S i hne.symm) hx hwx
  have hIncl : Ioo a b ⊆ U t ∪ V := by
    intro x hx
    obtain ⟨w,hw⟩ := hCover x hx
    by_cases he : w = t
    · exact Or.inl (he ▸ hw)
    · exact Or.inr (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨he,hw⟩⟩)
  refine ⟨t,isPreconnected_Ioo.subset_left_of_subset_union (hU t) hV hD hIncl
    ⟨r,hr,ht⟩,?_⟩
  intro w hw
  by_contra he
  exact Set.disjoint_left.mp (actual_origin_lifted_fan_interiors_pairwise S i (Ne.symm he))
    ht (hw r hr)

end WP.V5.Brownian.BC
