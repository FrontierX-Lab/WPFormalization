import Papers.WP.Proof.Geometry.ReflectionChamberDistance

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)

/-- Any determinant-one matrix of the genuine G acts trivially on its genuine even SL quotient. -/
lemma wallEven_projection_smul (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) (hd : A.det = 1) (x : ℍ) :
    OrbitSurface.projection (wallEvenSL Γ C o ho) (A • x) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) x := by
  have hmem : A ∈ (wallEvenSL Γ C o ho).map (Matrix.SpecialLinearGroup.mapGL ℝ) := by
    rw [wallEvenSL_image]
    exact ⟨hA, hd⟩
  obtain ⟨B, hB, rfl⟩ := hmem
  exact OrbitSurface.projection_smul (wallEvenSL Γ C o ho) ⟨B, hB⟩ x

/-- Equal genuine determinant signs give the same quotient-valued entire point map. -/
lemma wallEven_projection_det_eq (A B : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) (hB : B ∈ wallGeneratedGroup Γ C o ho)
    (hd : A.det = B.det) (x : ℍ) :
    OrbitSurface.projection (wallEvenSL Γ C o ho) (A • x) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) (B • x) := by
  have hAB := (wallGeneratedGroup Γ C o ho).mul_mem hA
    ((wallGeneratedGroup Γ C o ho).inv_mem hB)
  have hdet : (A * B⁻¹).det = 1 := by rw [map_mul, map_inv, hd, mul_inv_cancel]
  have hh := wallEven_projection_smul Γ C o ho (A * B⁻¹) hAB hdet (B • x)
  simpa only [mul_smul, inv_smul_smul] using hh

lemma wallOrbit_invariant (A : GL (Fin 2) ℝ) (hA : A ∈ wallGeneratedGroup Γ C o ho)
    (γ : Γ) (x : ℍ) :
    OrbitSurface.projection (wallEvenSL Γ C o ho) (A • (γ • x)) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) (A • x) := by
  let B := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
  have hB : B ∈ wallGeneratedGroup Γ C o ho := Subgroup.subset_closure (Or.inr ⟨γ, rfl⟩)
  have hmem := (wallGeneratedGroup Γ C o ho).mul_mem
    ((wallGeneratedGroup Γ C o ho).mul_mem hA hB)
    ((wallGeneratedGroup Γ C o ho).inv_mem hA)
  have hd : (A * B * A⁻¹).det = 1 := by
    simp only [B, map_mul, map_inv, Matrix.SpecialLinearGroup.det_mapGL,
      mul_one, mul_inv_cancel]
  have hh := wallEven_projection_smul Γ C o ho (A * B * A⁻¹) hmem hd (A • x)
  simpa only [B, mul_smul, inv_smul_smul, MulAction.compHom_smul_def,
    Subgroup.smul_def] using! hh

/-- Literal descent from the full original Γ orbit quotient, before restricting its image domain. -/
def wallOrbitLift (A : GL (Fin 2) ℝ) (hA : A ∈ wallGeneratedGroup Γ C o ho) :
    OrbitSurface Γ → OrbitSurface (wallEvenSL Γ C o ho) :=
  OrbitSurface.descend Γ
    (fun x : ℍ => OrbitSurface.projection (wallEvenSL Γ C o ho) (A • x))
    (wallOrbit_invariant Γ C o ho A hA)

/-- The SAME original image-domain subtype; no extension of its point carrier is made. -/
def wallOrbitMap (A : GL (Fin 2) ℝ) (hA : A ∈ wallGeneratedGroup Γ C o ho) :
    Space Γ C → OrbitSurface (wallEvenSL Γ C o ho) :=
  fun p => wallOrbitLift Γ C o ho A hA p.val

lemma wallOrbitMap_restricted (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) (x : C) :
    wallOrbitMap Γ C o ho A hA (restrictedProjection Γ C x) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) (A • x.val) := rfl

lemma wallOrbitMap_project (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) (base : C) (x : ℍ) (hx : x ∈ C) :
    wallOrbitMap Γ C o ho A hA (projection Γ C base x) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) (A • x) := by
  rw [projection_of_mem Γ C base x hx]
  rfl

lemma wallGenerated_matrix_isometry (hi : Invariant Γ C) (hconv : GeodesicallyConvex C)
    (A : GL (Fin 2) ℝ) (hA : A ∈ wallGeneratedGroup Γ C o ho) :
    Isometry (fun x : ℍ => A • x) := by
  let := wallGenerated_isometric Γ C hi hconv o ho
  exact isometry_smul ℍ (⟨A, hA⟩ : wallGeneratedGroup Γ C o ho)

section Metric
variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C)

/-- Both quotient metrics here are the canonical actual orbit metrics. -/
theorem wallOrbitMap_isometry (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) :
    let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    Isometry (wallOrbitMap Γ C o ho A hA) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  have hAi := wallGenerated_matrix_isometry Γ C o ho hi hconv A hA
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨x, rfl⟩ := restrictedProjection_surjective Γ C p
  obtain ⟨y, rfl⟩ := restrictedProjection_surjective Γ C q
  change dist (OrbitSurface.projection (wallEvenSL Γ C o ho) (A • x.val))
    (OrbitSurface.projection (wallEvenSL Γ C o ho) (A • y.val)) =
      dist (OrbitSurface.projection Γ x.val) (OrbitSurface.projection Γ y.val)
  apply le_antisymm
  · obtain ⟨γ, hγ⟩ := OrbitSurface.exists_dist_projection_eq Γ x.val y.val
    calc
      _ = dist (OrbitSurface.projection (wallEvenSL Γ C o ho) (A • x.val))
          (OrbitSurface.projection (wallEvenSL Γ C o ho) (A • (γ • y.val))) := by
            rw [wallOrbit_invariant Γ C o ho A hA γ y.val]
      _ ≤ dist (A • x.val) (A • (γ • y.val)) := OrbitSurface.dist_projection_le _ _ _
      _ = dist x.val (γ • y.val) := hAi.dist_eq _ _
      _ = _ := hγ.symm
  · obtain ⟨δ, hδ⟩ := OrbitSurface.exists_dist_projection_eq
      (wallEvenSL Γ C o ho) (A • x.val) (A • y.val)
    let B := Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℝ))
    have hB : B ∈ wallGeneratedGroup Γ C o ho := δ.property
    have hmem := (wallGeneratedGroup Γ C o ho).mul_mem
      ((wallGeneratedGroup Γ C o ho).mul_mem
        ((wallGeneratedGroup Γ C o ho).inv_mem hA) hB) hA
    obtain ⟨γ, hγ⟩ := wallGenerated_distance_lower Γ C hi hc hconv hgeo o ho
      (A⁻¹ * B * A) hmem x.val y.val x.property y.property
    calc
      _ = dist (OrbitSurface.projection Γ x.val) (OrbitSurface.projection Γ (γ • y.val)) := by
        rw [OrbitSurface.projection_smul]
      _ ≤ dist x.val (γ • y.val) := OrbitSurface.dist_projection_le _ _ _
      _ ≤ dist x.val ((A⁻¹ * B * A) • y.val) := hγ
      _ = dist (A • x.val) (δ • (A • y.val)) := by
        rw [← hAi.dist_eq]
        simp only [B, mul_smul, smul_inv_smul, MulAction.compHom_smul_def,
          Subgroup.smul_def]
      _ = _ := hδ.symm

end Metric

/-- The original chamber inclusion is literally the identity matrix upstairs. -/
def wallLeftMap : Space Γ C → OrbitSurface (wallEvenSL Γ C o ho) :=
  wallOrbitMap Γ C o ho 1 (wallGeneratedGroup Γ C o ho).one_mem

/-- The second copy uses a genuine original wall; its choice is independent downstairs. -/
def wallRightMap (i : BoundaryWall C) : Space Γ C → OrbitSurface (wallEvenSL Γ C o ho) :=
  wallOrbitMap Γ C o ho (wallReflection C o ho i)
    (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))

lemma wallLeftMap_restricted (x : C) :
    wallLeftMap Γ C o ho (restrictedProjection Γ C x) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) x.val := by
  change OrbitSurface.projection _ (1 • x.val) = _
  rw [one_smul]

lemma wallRightMap_restricted (i : BoundaryWall C) (x : C) :
    wallRightMap Γ C o ho i (restrictedProjection Γ C x) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) (wallReflection C o ho i • x.val) := rfl

theorem wallRightMap_independent (i j : BoundaryWall C) :
    wallRightMap Γ C o ho i = wallRightMap Γ C o ho j := by
  funext p
  obtain ⟨x, rfl⟩ := restrictedProjection_surjective Γ C p
  rw [wallRightMap_restricted, wallRightMap_restricted]
  exact wallEven_projection_det_eq Γ C o ho _ _
    (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) (Subgroup.subset_closure (Or.inl ⟨j, rfl⟩))
    ((reflectionLift_det _).trans (reflectionLift_det _).symm) x.val

/-- Every point of the actual original physical boundary satisfies the genuine two-copy triangle. -/
theorem wallMaps_boundary (hi : Invariant Γ C)
    (hgeo : LocallyGeodesicBoundary C) (i : BoundaryWall C) (p : Space Γ C)
    (hp : p ∈ boundary Γ C) : wallLeftMap Γ C o ho p = wallRightMap Γ C o ho i p := by
  obtain ⟨x, rfl⟩ := restrictedProjection_surjective Γ C p
  have hx : x.val ∈ frontier C := by
    change OrbitSurface.projection Γ x.val ∈ frontier (imageDomain Γ C) at hp
    exact (show OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) = frontier C from
      preimage_frontier Γ C hi) ▸ hp
  have hxu : x.val ∈ ⋃ j : BoundaryWall C, j.val := (boundaryWall_union C hgeo).symm ▸ hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hxu
  have hfix : wallReflection C o ho j • x.val = x.val := by
    rw [wallReflection, reflectionLift_action]
    exact (frameReflection_fixed_iff _ _).mpr ((wallFrame_spec C o ho j).1.symm ▸ hj)
  rw [wallRightMap_independent Γ C o ho i j, wallLeftMap_restricted,
    wallRightMap_restricted, hfix]

section Cover
variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The two entire genuine images cover the actual entire even quotient. -/
theorem wallMaps_whole_cover (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C) (i : BoundaryWall C) :
    range (wallLeftMap Γ C o ho) ∪ range (wallRightMap Γ C o ho i) =
      (univ : Set (OrbitSurface (wallEvenSL Γ C o ho))) := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective (wallEvenSL Γ C o ho) p
  obtain ⟨B, hB⟩ := wallGenerated_chamber_point Γ C hi hc hconv hgeo o ho x
  let y : C := ⟨(B : GL (Fin 2) ℝ) • x, hB⟩
  have hBi := (wallGeneratedGroup Γ C o ho).inv_mem B.property
  rcases wallGenerated_det_cases Γ C o ho (B : GL (Fin 2) ℝ)⁻¹ hBi with hd | hd
  · left
    refine ⟨restrictedProjection Γ C y, ?_⟩
    rw [wallLeftMap_restricted]
    have hh := wallEven_projection_smul Γ C o ho (B : GL (Fin 2) ℝ)⁻¹ hBi hd y.val
    simpa only [y, inv_smul_smul] using hh.symm
  · right
    refine ⟨restrictedProjection Γ C y, ?_⟩
    rw [wallRightMap_restricted]
    have hh := wallEven_projection_det_eq Γ C o ho _ _
      (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) hBi
      ((reflectionLift_det _).trans hd.symm) y.val
    simpa only [y, inv_smul_smul] using hh

end Cover
end WP.Geometry.HyperbolicModel.ConvexDomain
