import Papers.WP.Proof.Geometry.ActualCoreAmbientBoundary.SeparatedLines
import Papers.WP.Proof.Geometry.ActualCorePrimitivity.AxisOverlap

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientBoundary
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open ConvexDomain FiniteCut

/-- Full genuine geodesic lines in two genuine convex domains with
nonempty disjoint interiors cannot cross, even along their boundaries. -/
theorem lines_eq_of_disjoint_interiors (C D : Set ℍ)
    (hC : GeodesicallyConvex C) (hD : GeodesicallyConvex D)
    (hCI : (interior C).Nonempty) (hDI : (interior D).Nonempty)
    (hdis : Disjoint (interior C) (interior D)) (P Q : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ C) (hQ : range (conjugateAxis Q) ⊆ D)
    (s t : ℝ) (hcontact : conjugateAxis Q t = conjugateAxis P s) :
    range (conjugateAxis P) = range (conjugateAxis Q) := by
  let R := P * diagonal s
  let S := (fun x : ℍ => R • x) ⁻¹' C
  let T := (fun x : ℍ => R • x) ⁻¹' D
  let M := R⁻¹ * Q
  have hS : GeodesicallyConvex S := geodesicallyConvex_smul_preimage C hC R
  have hT : GeodesicallyConvex T := geodesicallyConvex_smul_preimage D hD R
  have hpreC : interior S = (fun x : ℍ => R • x) ⁻¹' interior C :=
    BoundaryPrimitive.smul_preimage_interior R C
  have hpreD : interior T = (fun x : ℍ => R • x) ⁻¹' interior D :=
    BoundaryPrimitive.smul_preimage_interior R D
  have hSI : (interior S).Nonempty := by
    obtain ⟨x, hx⟩ := hCI
    refine ⟨R⁻¹ • x, ?_⟩
    rw [hpreC]
    change R • (R⁻¹ • x) ∈ interior C
    simpa only [smul_inv_smul] using hx
  have hTI : (interior T).Nonempty := by
    obtain ⟨x, hx⟩ := hDI
    refine ⟨R⁻¹ • x, ?_⟩
    rw [hpreD]
    change R • (R⁻¹ • x) ∈ interior D
    simpa only [smul_inv_smul] using hx
  have hST : Disjoint (interior S) (interior T) := by
    rw [hpreC, hpreD]
    exact hdis.preimage _
  have haxis : range axis ⊆ S := by
    rintro x ⟨u, rfl⟩
    change R • axis u ∈ C
    simpa only [R, mul_smul, diagonal_axis, conjugateAxis] using hP (mem_range_self (u + s))
  have hline : range (conjugateAxis M) ⊆ T := by
    rintro x ⟨u, rfl⟩
    change R • ((R⁻¹ * Q) • axis u) ∈ D
    simpa only [mul_smul, smul_inv_smul, conjugateAxis] using hQ (mem_range_self u)
  have hMcontact : conjugateAxis M t = axis 0 := by
    apply (isometry_smul ℍ R).injective
    change R • ((R⁻¹ * Q) • axis t) = R • axis 0
    simp only [mul_smul, smul_inv_smul]
    change conjugateAxis Q t = R • axis 0
    rw [hcontact]
    simp only [R, mul_smul, diagonal_axis, zero_add, conjugateAxis]
  have hzero := line_zero_of_disjoint_interiors S T hS hT hSI hTI hST haxis M hline t hMcontact
  have hQR : range (conjugateAxis Q) ⊆ range (conjugateAxis R) := by
    rintro x ⟨u, rfl⟩
    apply (frame_axis_iff R _).mpr
    simpa only [M, conjugateAxis, mul_smul] using hzero u
  have hRrange : range (conjugateAxis R) = range (conjugateAxis P) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u + s, by simp only [R, conjugateAxis, mul_smul, diagonal_axis]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u - s, by simp only [R, conjugateAxis, mul_smul, diagonal_axis, sub_add_cancel]⟩
  exact hRrange.symm.trans (geodesicLine_eq_of_subset Q R hQR).symm

end WP.V5.Stage1.CoreAmbientBoundary
