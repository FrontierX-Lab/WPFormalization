import Papers.WP.Proof.Geometry.ActualReflectionClosedDomain
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial FiniteCut WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- Every point outside the SAME closed C belongs to an actual original full-wall exterior. -/
theorem outside_covered_by_walls (C : Set ℍ) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (y : ℍ) (hy : y ∉ C) : ∃ i : BoundaryWall C, y ∈ wallOutside C o ho i := by
  let f : Icc (0 : ℝ) 1 → ℍ := fun t => kleinSegment o y t
  have hf : Continuous f := (continuous_kleinSegment o).comp
    (continuous_const.prodMk continuous_id)
  have hne : (f ⁻¹' C).Nonempty := by
    refine ⟨⟨0, by norm_num⟩, ?_⟩
    change kleinSegment o y ⟨0, by norm_num⟩ ∈ C
    rw [kleinSegment_zero]
    exact interior_subset ho
  have hnu : f ⁻¹' C ≠ univ := by
    intro he
    have h1 : (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ f ⁻¹' C := he ▸ mem_univ _
    change kleinSegment o y ⟨1, by norm_num⟩ ∈ C at h1
    rw [kleinSegment_one] at h1
    exact hy h1
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨hne, hnu⟩
  have hw : f t ∈ frontier C := hf.frontier_preimage_subset C ht
  have ht1 : (t : ℝ) < 1 := by
    by_contra hn
    have he : t = (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) :=
      Subtype.ext (le_antisymm t.property.2 (le_of_not_gt hn))
    have hmem := hc.frontier_subset hw
    change kleinSegment o y t ∈ C at hmem
    rw [he, kleinSegment_one] at hmem
    exact hy hmem
  have hwu : f t ∈ ⋃ i : BoundaryWall C, i.val := (boundaryWall_union C hgeo).symm ▸ hw
  obtain ⟨i, hwi⟩ := mem_iUnion.mp hwu
  let P := wallFrame C o ho i
  have hzero : boundaryAxisAffine P (klein (kleinSegment o y t)) = 0 :=
    (boundaryAxisAffine_zero_iff P (f t)).mpr ((wallFrame_spec C o ho i).1.symm ▸ hwi)
  rw [klein_kleinSegment, cut_affine_combo _ _ _ _ _ (by ring)] at hzero
  have hpos : 0 < boundaryAxisAffine P (klein o) :=
    (boundaryAffine_pos_iff P o).mpr (wallFrame_spec C o ho i).2
  refine ⟨i, (boundaryAffine_neg_iff P y).mp ?_⟩
  by_contra hn
  have hh₁ := mul_pos (sub_pos.mpr ht1) hpos
  have hh₂ := mul_nonneg t.property.1 (le_of_not_gt hn)
  linarith

/-- A genuine reflection strictly decreases distance from a point on the opposite strict side. -/
theorem frameReflection_strict_distance (P : SL(2, ℝ)) (z y : ℍ)
    (hz : 0 < (P⁻¹ • z).re) (hy : (P⁻¹ • y).re < 0) :
    dist z (frameReflection P y) < dist z y := by
  let a := P⁻¹ • z
  let b := P⁻¹ • y
  have hre : ((UpperHalfPlane.J • b : ℍ) : ℂ).re = -b.re := by
    rw [UpperHalfPlane.coe_J_smul]
    simp
  have him : (UpperHalfPlane.J • b).im = b.im := by
    change ((UpperHalfPlane.J • b : ℍ) : ℂ).im = b.im
    rw [UpperHalfPlane.coe_J_smul]
    simp
  have hcomplex : dist (a : ℂ) (UpperHalfPlane.J • b : ℍ) < dist (a : ℂ) (b : ℂ) := by
    rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, hre]
    change Real.sqrt ((a.re - -b.re)^2 + (a.im - (UpperHalfPlane.J • b).im)^2) < _
    rw [him]
    apply Real.sqrt_lt_sqrt (by positivity)
    change (a.re - -b.re)^2 + (a.im - b.im)^2 <
      (a.re - b.re)^2 + (a.im - b.im)^2
    have hneg : a.re * b.re < 0 := mul_neg_of_pos_of_neg hz hy
    nlinarith only [hneg]
  have hnorm : dist a (UpperHalfPlane.J • b) < dist a b := by
    rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, him]
    apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 2)
    apply Real.arsinh_strictMono
    exact (div_lt_div_iff_of_pos_right (mul_pos (by norm_num)
      (Real.sqrt_pos.mpr (mul_pos a.im_pos b.im_pos)))).mpr hcomplex
  rw [← (isometry_smul ℍ P⁻¹).dist_eq z (frameReflection P y),
    ← (isometry_smul ℍ P⁻¹).dist_eq z y]
  have heval : P⁻¹ • frameReflection P y = UpperHalfPlane.J • (P⁻¹ • y) := by
    change P⁻¹ • (P • (UpperHalfPlane.J • (P⁻¹ • y))) = _
    exact inv_smul_smul P _
  rw [heval]
  exact hnorm

/-- The actual whole orbit has a genuine distance minimizer, from a finite original bound. -/
theorem wallGenerated_orbit_minimum (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (x : ℍ) :
    ∃ A : wallGeneratedGroup Γ C o ho, ∀ B : wallGeneratedGroup Γ C o ho,
      dist o ((A : GL (Fin 2) ℝ) • x) ≤ dist o ((B : GL (Fin 2) ℝ) • x) := by
  let : IsIsometricSMul (wallGeneratedGroup Γ C o ho) ℍ :=
    wallGenerated_isometric Γ C hi hconv o ho
  let S : Set (wallGeneratedGroup Γ C o ho) := {A | dist o ((A : GL (Fin 2) ℝ) • x) ≤ dist o x}
  have hs : S.Finite := by
    apply (wallGenerated_finite_displacement Γ C hi hc hconv hgeo o ho
      (dist o x + dist x o)).subset
    intro A hA
    have hh := dist_triangle o (A • x) (A • o)
    rw [(isometry_smul ℍ A).dist_eq] at hh
    change dist o (A • o) ≤ dist o x + dist x o
    change dist o (A • x) ≤ dist o x at hA
    linarith only [hh, hA]
  have hne : S.Nonempty := ⟨1, by simp only [S, mem_ofPred_eq, Subgroup.coe_one, one_smul, le_refl]⟩
  obtain ⟨A, hA, hmin⟩ := Set.exists_min_image S
    (fun A => dist o ((A : GL (Fin 2) ℝ) • x)) hs hne
  refine ⟨A, ?_⟩
  intro B
  by_cases hB : B ∈ S
  · exact hmin B hB
  · exact hA.trans (le_of_lt (lt_of_not_ge hB))

/-- Genuine minimizing reflection descent puts EVERY original H point in a G translate of C. -/
theorem wallGenerated_chamber_point (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (x : ℍ) :
    ∃ A : wallGeneratedGroup Γ C o ho, (A : GL (Fin 2) ℝ) • x ∈ C := by
  obtain ⟨A, hmin⟩ := wallGenerated_orbit_minimum Γ C hi hc hconv hgeo o ho x
  refine ⟨A, ?_⟩
  by_contra hn
  obtain ⟨i, hiout⟩ := outside_covered_by_walls C hc hgeo o ho ((A : GL (Fin 2) ℝ) • x) hn
  let B : wallGeneratedGroup Γ C o ho := ⟨wallReflection C o ho i * (A : GL (Fin 2) ℝ),
    (wallGeneratedGroup Γ C o ho).mul_mem (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) A.property⟩
  have hshort := frameReflection_strict_distance (wallFrame C o ho i) o
    ((A : GL (Fin 2) ℝ) • x) (wallFrame_spec C o ho i).2 hiout
  have he : dist o ((B : GL (Fin 2) ℝ) • x) < dist o ((A : GL (Fin 2) ℝ) • x) := by
    simpa only [B, mul_smul, wallReflection, reflectionLift_action] using! hshort
  exact (hmin B).not_gt he

theorem wallGenerated_chamber_cover (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) :
    (⋃ A : wallGeneratedGroup Γ C o ho, (fun x : ℍ => (A : GL (Fin 2) ℝ) • x) '' C) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨A, hA⟩ := wallGenerated_chamber_point Γ C hi hc hconv hgeo o ho x
  refine mem_iUnion.mpr ⟨A⁻¹, (A : GL (Fin 2) ℝ) • x, hA, ?_⟩
  exact inv_smul_smul (A : GL (Fin 2) ℝ) x

end WP.Geometry.HyperbolicModel.ConvexDomain
