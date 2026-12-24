import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialInteriorBridge

/-! The two sides selected by the ordered finite poles delimit exactly the
interior and closed support of the actual normalized cuff contact. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicModel.FiniteCut

namespace WP.V5.Brownian.BC

private theorem axial_between_mem_open_segment {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    klein (axis b) ∈ openSegment ℝ (klein (axis a)) (klein (axis c)) := by
  apply mem_openSegment_of_ne_left_right
  · exact fun h => hab.ne (isometry_axis.injective (klein_injective h))
  · exact fun h => hbc.ne (isometry_axis.injective (klein_injective h)).symm
  apply metric_between_mem_klein_segment
  simp only [isometry_axis.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hab),
    abs_of_neg (sub_neg.mpr hbc),abs_of_neg (sub_neg.mpr (hab.trans hbc))]
  ring

private theorem ideal_triangle_open_side_not_interior (a b c p : ℂ) (h : 0 < orient a b c)
    (hp : p ∈ openSegment ℝ a b) : p ∉ interior (convexHull ℝ ({a,b,c} : Set ℂ)) := by
  have hab : a ≠ b := by
    intro he
    subst b
    simp [orient] at h
  have hSub : convexHull ℝ ({a,b,c} : Set ℂ) ⊆ {q | 0 ≤ orient a b q} :=
    convexHull_orient_nonneg a b _ (by
      rintro _ (rfl | rfl | rfl)
      · simp
      · simp
      · exact h.le)
  intro hInt
  have hPos := interior_orient_pos a b p hab (interior_mono hSub hInt)
  obtain ⟨s,t,_,_,hst,he⟩ := hp
  rw [←he,orient_combo a b a b s t hst,orient_self_left,orient_self_right,
    mul_zero,mul_zero,add_zero] at hPos
  exact (lt_irrefl _ hPos)

private theorem rotate_triangle_hull (a b c : ℂ) :
    convexHull ℝ ({b,c,a} : Set ℂ) = convexHull ℝ ({a,b,c} : Set ℂ) := by
  apply congrArg (convexHull ℝ)
  ext p
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

/-- The actual incoming and outgoing walls of a physical triangle are read
in increasing axial arclength from the signs of its ordered three poles. -/
theorem actual_origin_fn_axial_tile_contact_exact_intervals {x b c : ℝ}
    (hxb : x < b) (hbc : b < c) (hx : x < 0) (hb : b ≠ 0) (hc : 0 < c) :
    let a₀ := finiteKleinIdeal x
    let a₁ := finiteKleinIdeal b
    let a₂ := finiteKleinIdeal c
    let u := if 0 < b then x else b
    let v := if 0 < b then b else c
    let lo := actualOriginAxisCrossingParameter u v
    let hi := actualOriginAxisCrossingParameter x c
    let T := convexHull ℝ ({a₀,a₁,a₂} : Set ℂ)
    lo < hi ∧
      klein (axis lo) ∈ openSegment ℝ (finiteKleinIdeal u) (finiteKleinIdeal v) ∧
      klein (axis hi) ∈ openSegment ℝ a₀ a₂ ∧
      (∀ r, klein (axis r) ∈ interior T ↔ r ∈ Ioo lo hi) ∧
      (∀ r, klein (axis r) ∈ T ↔ r ∈ Icc lo hi) := by
  intro a₀ a₁ a₂ u v lo hi T
  have hO : 0 < orient a₀ a₁ a₂ := actual_origin_finite_axial_triangle_orientation hxb hbc
  have hOA : 0 < orient a₁ a₂ a₀ := by rwa [←orient_cyclic a₀ a₁ a₂]
  have hOB : 0 < orient a₂ a₀ a₁ := by rwa [orient_cyclic a₂ a₀ a₁]
  have hSides : lo < hi ∧
      klein (axis lo) ∈ openSegment ℝ (finiteKleinIdeal u) (finiteKleinIdeal v) ∧
      klein (axis hi) ∈ openSegment ℝ a₀ a₂ ∧
      (∀ r ∈ Ioo lo hi, klein (axis r) ∈ interior T) ∧
      klein (axis lo) ∉ interior T ∧ klein (axis hi) ∉ interior T := by
    by_cases h : 0 < b
    · have he := actual_origin_fn_one_negative_axis_entry_exit hx h hbc
      have hlo : lo = actualOriginAxisCrossingParameter x b := by simp [lo,u,v,h]
      have huv : u = x ∧ v = b := by simp [u,v,h]
      refine ⟨hlo.symm ▸ he.1,?_,?_,?_,?_,?_⟩
      · rw [hlo,huv.1,huv.2]
        exact he.2.1
      · rw [openSegment_symm]
        exact he.2.2
      · rw [hlo]
        exact fun _ hr => actual_origin_fn_one_negative_axis_inside_between_crossings hx h hbc hr
      · rw [hlo]
        exact ideal_triangle_open_side_not_interior a₀ a₁ a₂ _ hO he.2.1
      · have hC := ideal_triangle_open_side_not_interior a₂ a₀ a₁ _ hOB he.2.2
        simpa only [rotate_triangle_hull a₁ a₂ a₀,rotate_triangle_hull a₀ a₁ a₂] using hC
    · have hB := lt_of_le_of_ne (le_of_not_gt h) hb
      have he := actual_origin_fn_two_negative_axis_entry_exit hxb hB hc
      have hlo : lo = actualOriginAxisCrossingParameter b c := by simp [lo,u,v,h]
      have huv : u = b ∧ v = c := by simp [u,v,h]
      refine ⟨hlo.symm ▸ he.1,?_,?_,?_,?_,?_⟩
      · rw [hlo,huv.1,huv.2]
        exact he.2.1
      · rw [openSegment_symm]
        exact he.2.2
      · rw [hlo]
        exact fun _ hr => actual_origin_fn_two_negative_axis_inside_between_crossings hxb hB hc hr
      · rw [hlo]
        have hC := ideal_triangle_open_side_not_interior a₁ a₂ a₀ _ hOA he.2.1
        simpa only [rotate_triangle_hull a₀ a₁ a₂] using hC
      · have hC := ideal_triangle_open_side_not_interior a₂ a₀ a₁ _ hOB he.2.2
        simpa only [rotate_triangle_hull a₁ a₂ a₀,rotate_triangle_hull a₀ a₁ a₂] using hC
  obtain ⟨hOrd,hLo,hHi,hInterior,hLoOut,hHiOut⟩ := hSides
  have hT : Convex ℝ T := convex_convexHull ℝ _
  obtain ⟨p,hp⟩ := exists_between hOrd
  have hP : klein (axis p) ∈ interior T := hInterior p hp
  have hClosed (r : ℝ) (hr : klein (axis r) ∈ T) : r ∈ Icc lo hi := by
    constructor
    · by_contra! h
      exact hLoOut (hT.openSegment_self_interior_subset_interior hr hP
        (axial_between_mem_open_segment h hp.1))
    · by_contra! h
      exact hHiOut (hT.openSegment_interior_self_subset_interior hP hr
        (axial_between_mem_open_segment hp.2 h))
  refine ⟨hOrd,hLo,hHi,?_,?_⟩
  · intro r
    refine ⟨fun h => ?_,hInterior r⟩
    have hC := hClosed r (interior_subset h)
    refine ⟨lt_of_le_of_ne hC.1 (fun he => hLoOut (he.symm ▸ h)),
      lt_of_le_of_ne hC.2 (fun he => hHiOut (he ▸ h))⟩
  · refine fun r => ⟨hClosed r,fun hr => ?_⟩
    have hClosedT : IsClosed T := (Set.toFinite (_ : Set ℂ)).isCompact_convexHull ℝ |>.isClosed
    let f := fun r => klein (axis r)
    have hF : Continuous f := continuous_klein.comp isometry_axis.continuous
    have hMap : Ioo lo hi ⊆ f ⁻¹' T := by
      intro r hr
      change klein (axis r) ∈ T
      exact interior_subset (hInterior r hr)
    have hZ := closure_minimal hMap (hClosedT.preimage hF)
    rw [closure_Ioo hOrd.ne] at hZ
    exact hZ hr

end WP.V5.Brownian.BC
