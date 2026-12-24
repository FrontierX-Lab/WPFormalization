import Papers.WP.Proof.Geometry.ActualCorePrimitivity.ConvexOverlap
import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes
import Papers.WP.Proof.Geometry.CompactConvexTrueFaces
import Papers.WP.Proof.Geometry.HyperbolicCoincidentAxis
import Papers.WP.Proof.Geometry.FrameOrientation

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.BoundaryPrimitive
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open ConvexDomain WP.Geometry.HyperbolicGaussBonnet

theorem smul_preimage_interior (M : SL(2, ℝ)) (C : Set ℍ) :
    interior ((fun x : ℍ => M • x) ⁻¹' C) = (fun x : ℍ => M • x) ⁻¹' interior C := by
  have ho : IsOpenMap (fun x : ℍ => M • x) := (Homeomorph.smul M).isOpenMap
  exact (ho.preimage_interior_eq_interior_preimage (isometry_smul ℍ M).continuous C).symm

theorem diagonal_positive_re_iff (M : SL(2, ℝ)) (hb : M 0 1 = 0) (hc : M 1 0 = 0) (x : ℍ) :
    0 < (M • x).re ↔ 0 < x.re := by
  have hdet : M 0 0 * M 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hb, hc, zero_mul, sub_zero] using M.property
  have hd : M 1 1 ≠ 0 := by intro h; rw [h, mul_zero] at hdet; norm_num at hdet
  have he : (M • x).re = x.re / (M 1 1) ^ 2 := by
    rw [specialLinear_smul_re]
    simp only [hb, hc, zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
    congr 1
    calc
      M 0 0 * x.re * M 1 1 = (M 0 0 * M 1 1) * x.re := by ring
      _ = x.re := by rw [hdet, one_mul]
  rw [he, lt_div_iff₀ (sq_pos_of_ne_zero hd), zero_mul]

/-- Convex domains containing the whole imaginary axis and with an actual
positive-side interior point overlap their positive diagonal translate.
This is proved from actual Klein convexity and Mathlib separation. -/
theorem diagonal_domain_interiors_overlap (C : Set ℍ) (hC : GeodesicallyConvex C)
    (hAxis : range axis ⊆ C) (o : ℍ) (ho : o ∈ interior C) (hoRe : 0 < o.re)
    (M : SL(2, ℝ)) (hb : M 0 1 = 0) (hc : M 1 0 = 0) :
    ∃ x : ℍ, x ∈ interior C ∧ M • x ∈ interior C := by
  let D : Set ℍ := (fun x : ℍ => M • x) ⁻¹' C
  have hD : GeodesicallyConvex D := geodesicallyConvex_smul_preimage C hC M
  have hAxisD : range axis ⊆ D := by
    rintro _ ⟨t, rfl⟩
    change M • axis t ∈ C
    rw [WP.Geometry.HyperbolicBoundary.smul_axis_of_offDiagonal_zero M hb hc]
    exact hAxis (mem_range_self _)
  have hoD : M⁻¹ • o ∈ interior D := by
    change M⁻¹ • o ∈ interior ((fun x : ℍ => M • x) ⁻¹' C)
    rw [smul_preimage_interior M C]
    change M • (M⁻¹ • o) ∈ interior C
    simpa only [smul_inv_smul] using ho
  have hoDRe : 0 < (M⁻¹ • o).re := by
    apply (diagonal_positive_re_iff M hb hc (M⁻¹ • o)).mp
    simpa only [smul_inv_smul] using hoRe
  have hk0 : klein (axis 0) = 0 := by
    apply Complex.ext <;> norm_num [klein, kleinDenom, axis]
  let q := klein (axis 1)
  have hqRe : q.re = 0 := by
    change 2 * (axis 1).re / kleinDenom (axis 1) = 0
    rw [axis_re, mul_zero, zero_div]
  have hqIm : q.im ≠ 0 := by
    intro h
    have hq0 : q = 0 := Complex.ext hqRe h
    have he : axis 1 = axis 0 := klein_injective (hq0.trans hk0.symm)
    have hh := isometry_axis.injective he
    norm_num at hh
  have hoK : klein o ∈ interior (klein '' C) := by
    change o ∈ klein ⁻¹' interior (klein '' C)
    rwa [preimage_interior_klein_image]
  have hoDK : klein (M⁻¹ • o) ∈ interior (klein '' D) := by
    change M⁻¹ • o ∈ klein ⁻¹' interior (klein '' D)
    rwa [preimage_interior_klein_image]
  have hposC : 0 < (klein o).re := div_pos (mul_pos (by norm_num) hoRe) (kleinDenom_pos o)
  have hposD : 0 < (klein (M⁻¹ • o)).re :=
    div_pos (mul_pos (by norm_num) hoDRe) (kleinDenom_pos _)
  obtain ⟨w, hwC, hwD⟩ := same_side_convex_interiors_meet (klein '' C) (klein '' D)
    (convex_klein_image C hC) (convex_klein_image D hD)
    ⟨axis 0, hAxis (mem_range_self 0), hk0⟩ ⟨axis 0, hAxisD (mem_range_self 0), hk0⟩
    q hqRe hqIm ⟨axis 1, hAxis (mem_range_self 1), rfl⟩
    ⟨axis 1, hAxisD (mem_range_self 1), rfl⟩ _ _ hoK hoDK hposC hposD
  obtain ⟨x, _, hxw⟩ := interior_subset hwC
  have hxC : x ∈ interior C := by
    have hh : x ∈ klein ⁻¹' interior (klein '' C) := by
      change klein x ∈ interior (klein '' C)
      rw [hxw]
      exact hwC
    rwa [preimage_interior_klein_image] at hh
  have hxD : x ∈ interior D := by
    have hh : x ∈ klein ⁻¹' interior (klein '' D) := by
      change klein x ∈ interior (klein '' D)
      rw [hxw]
      exact hwD
    rwa [preimage_interior_klein_image] at hh
  refine ⟨x, hxC, ?_⟩
  change x ∈ interior ((fun x : ℍ => M • x) ⁻¹' C) at hxD
  rw [smul_preimage_interior M C] at hxD
  exact hxD

/-- Actual same-side overlap in an arbitrary normalized boundary frame.
No boundary regularity, root-closure or desired overlap is assumed. -/
theorem framed_domain_interiors_overlap (C : Set ℍ) (hC : GeodesicallyConvex C)
    (P : SL(2, ℝ)) (hAxis : range (conjugateAxis P) ⊆ C)
    (o : ℍ) (ho : o ∈ interior C) (hoRe : 0 < (P⁻¹ • o).re)
    (A : SL(2, ℝ)) (hb : (P⁻¹ * A * P) 0 1 = 0) (hc : (P⁻¹ * A * P) 1 0 = 0) :
    ∃ x : ℍ, x ∈ interior C ∧ A • x ∈ interior C := by
  let D : Set ℍ := (fun x : ℍ => P • x) ⁻¹' C
  have hD : GeodesicallyConvex D := geodesicallyConvex_smul_preimage C hC P
  have hAxisD : range axis ⊆ D := by
    rintro _ ⟨t, rfl⟩
    exact hAxis (mem_range_self t)
  have hoD : P⁻¹ • o ∈ interior D := by
    change P⁻¹ • o ∈ interior ((fun x : ℍ => P • x) ⁻¹' C)
    rw [smul_preimage_interior P C]
    change P • (P⁻¹ • o) ∈ interior C
    simpa only [smul_inv_smul] using ho
  obtain ⟨x, hxD, hMxD⟩ := diagonal_domain_interiors_overlap D hD hAxisD _ hoD hoRe (P⁻¹ * A * P) hb hc
  have hxC : P • x ∈ interior C := by
    change x ∈ interior ((fun x : ℍ => P • x) ⁻¹' C) at hxD
    rw [smul_preimage_interior P C] at hxD
    exact hxD
  have hMxC : P • ((P⁻¹ * A * P) • x) ∈ interior C := by
    change (P⁻¹ * A * P) • x ∈ interior ((fun x : ℍ => P • x) ⁻¹' C) at hMxD
    rw [smul_preimage_interior P C] at hMxD
    exact hMxD
  refine ⟨P • x, hxC, ?_⟩
  simpa only [mul_smul, smul_inv_smul] using hMxC

end WP.V5.Stage1.BoundaryPrimitive
