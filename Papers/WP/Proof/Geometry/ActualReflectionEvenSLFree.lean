import Papers.WP.Proof.Geometry.ActualReflectionChamberCover

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

/-- The actual determinant-one part, as a concrete subgroup of the original SL matrices. -/
def wallEvenSL (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) :
    Subgroup SL(2, ℝ) := (wallGeneratedGroup Γ C o ho).comap (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- Its entire GL image is exactly the determinant-one part of the SAME actual generated G. -/
theorem wallEvenSL_image (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ)
    (o : ℍ) (ho : o ∈ interior C) :
    (wallEvenSL Γ C o ho).map (Matrix.SpecialLinearGroup.mapGL ℝ) =
      wallGeneratedGroup Γ C o ho ⊓ (Matrix.GeneralLinearGroup.det : GL (Fin 2) ℝ →* ℝˣ).ker := by
  ext A
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨hP, Matrix.SpecialLinearGroup.det_mapGL P⟩
  · rintro ⟨hA, hd⟩
    have hdet : A.val.det = 1 := congrArg Units.val hd
    let P : SL(2, ℝ) := ⟨A.val, hdet⟩
    have he : Matrix.SpecialLinearGroup.mapGL ℝ P = A := by
      apply Units.ext
      ext i j
      simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      rfl
    have hPm : P ∈ wallEvenSL Γ C o ho := by
      change Matrix.SpecialLinearGroup.mapGL ℝ P ∈ wallGeneratedGroup Γ C o ho
      rwa [he]
    exact ⟨P, hPm, he⟩

lemma wallEvenSL_contains (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ)
    (o : ℍ) (ho : o ∈ interior C) : Γ ≤ wallEvenSL Γ C o ho := by
  intro γ hγ
  exact Subgroup.subset_closure (Or.inr ⟨⟨γ, hγ⟩, rfl⟩)

/-- The original stabilizer embeds by the original matrix, with no new deck representative. -/
def wallEvenSLInclusion (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) :
    Γ →* wallEvenSL Γ C o ho := Subgroup.inclusion (wallEvenSL_contains Γ C o ho)

lemma wallEvenSLInclusion_matrix (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ) :
    (wallEvenSLInclusion Γ C o ho γ : SL(2, ℝ)) = (γ : SL(2, ℝ)) := rfl

/-- Moving a fixed point into the original chamber reduces positive determinant isotropy
 to the proved closed-C classification, whose only nontrivial case has negative determinant. -/
theorem wallGenerated_det_one_fixed (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) (hd : A.det = 1)
    (x : ℍ) (hfix : A • x = x) : A = 1 := by
  obtain ⟨B, hxC⟩ := wallGenerated_chamber_point Γ C hi hc hconv hgeo o ho x
  let D : GL (Fin 2) ℝ := (B : GL (Fin 2) ℝ) * A * (B : GL (Fin 2) ℝ)⁻¹
  have hD : D ∈ wallGeneratedGroup Γ C o ho :=
    (wallGeneratedGroup Γ C o ho).mul_mem
      ((wallGeneratedGroup Γ C o ho).mul_mem B.property hA)
      ((wallGeneratedGroup Γ C o ho).inv_mem B.property)
  have hDf : D • ((B : GL (Fin 2) ℝ) • x) = (B : GL (Fin 2) ℝ) • x := by
    simp only [D, mul_smul, inv_smul_smul, hfix]
  have hDd : D.det = 1 := by
    simp only [D, map_mul, map_inv, hd, mul_one, mul_inv_cancel]
  have hDone : D = 1 := by
    rcases wallGenerated_fixed_closed Γ C hi hc hconv hgeo o ho D hD _ hxC hDf with
      he | ⟨i, he, _hi⟩
    · exact he
    · have hn : (1 : ℝˣ) ≠ -1 := by norm_num
      have hneg : D.det = -1 := by rw [he]; exact reflectionLift_det (wallFrame C o ho i)
      exact (hn (hDd.symm.trans hneg)).elim
  calc
    A = (B : GL (Fin 2) ℝ)⁻¹ * D * (B : GL (Fin 2) ℝ) := by dsimp only [D]; group
    _ = 1 := by rw [hDone]; group

/-- Whole-H freeness is proved through the actual chamber and genuine closed-boundary isotropy. -/
theorem wallEvenSL_free (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) : IsCancelSMul (wallEvenSL Γ C o ho) ℍ := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro A x hfix
  have hfx : Matrix.SpecialLinearGroup.mapGL ℝ (A : SL(2, ℝ)) • x = x := by
    simpa only [Subgroup.smul_def, MulAction.compHom_smul_def] using! hfix
  have he := wallGenerated_det_one_fixed Γ C hi hc hconv hgeo o ho
    (Matrix.SpecialLinearGroup.mapGL ℝ (A : SL(2, ℝ))) A.property
    (Matrix.SpecialLinearGroup.det_mapGL _) x hfx
  apply Subtype.ext
  exact Matrix.SpecialLinearGroup.mapGL_injective (he.trans (map_one _).symm)

/-- Discreteness concerns the original inherited SL topology and the original SL action. -/
theorem wallEvenSL_discrete (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) : DiscreteTopology (wallEvenSL Γ C o ho) := by
  obtain ⟨ε, hε, hgap⟩ := wallGenerated_uniform_gap Γ C hi hc hconv hgeo o ho
  have he : ({1} : Set (wallEvenSL Γ C o ho)) =
      (fun A : wallEvenSL Γ C o ho => (A : SL(2, ℝ)) • o) ⁻¹' ball o ε := by
    ext A
    constructor
    · intro hA
      rw [mem_singleton_iff] at hA
      simp only [hA, Subgroup.coe_one, one_smul, mem_preimage]
      exact mem_ball_self hε
    · intro hA
      rw [mem_singleton_iff]
      by_contra hn
      let B : wallGeneratedGroup Γ C o ho :=
        ⟨Matrix.SpecialLinearGroup.mapGL ℝ (A : SL(2, ℝ)), A.property⟩
      have hB : B ≠ 1 := by
        intro hB
        apply hn
        apply Subtype.ext
        apply Matrix.SpecialLinearGroup.mapGL_injective (S := ℝ)
        exact (congrArg (fun D : wallGeneratedGroup Γ C o ho => (D : GL (Fin 2) ℝ)) hB).trans
          (map_one _).symm
      have hh := hgap B hB
      have hlt : dist o ((B : GL (Fin 2) ℝ) • o) < ε := by
        simpa only [B, mem_preimage, mem_ball, dist_comm, MulAction.compHom_smul_def] using! hA
      exact hh.not_gt hlt
  apply discreteTopology_of_isOpen_singleton_one
  rw [he]
  apply isOpen_ball.preimage
  fun_prop

theorem wallEvenSL_proper (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) :
    ProperlyDiscontinuousSMul (wallEvenSL Γ C o ho) ℍ ∧
      ProperSMul (wallEvenSL Γ C o ho) ℍ := by
  let : DiscreteTopology (wallEvenSL Γ C o ho) :=
    wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  exact ⟨inferInstance, inferInstance⟩

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Normal original data supplies the SAME closed chamber, full cover
 and real free even SL group. -/
theorem actual_cut_evenSL_chamber (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    ∃ ho : z ∈ interior (pieceDomain Δ F z),
      let C := pieceDomain Δ F z
      let Γ := pieceGroup Δ F z
      let G := wallGeneratedGroup Γ C z ho
      let E := wallEvenSL Γ C z ho
      (∀ y ∉ C, ∃ i : BoundaryWall C, y ∈ wallOutside C z ho i) ∧
      (⋃ A : G, (fun x : ℍ => (A : GL (Fin 2) ℝ) • x) '' C) = univ ∧
      (∀ (A : GL (Fin 2) ℝ), A ∈ G → ∀ x ∈ C, A • x = x →
        A = 1 ∨ ∃ i : BoundaryWall C, A = wallReflection C z ho i ∧ x ∈ i.val) ∧
      E.map (Matrix.SpecialLinearGroup.mapGL ℝ) =
        G ⊓ (Matrix.GeneralLinearGroup.det : GL (Fin 2) ℝ →* ℝˣ).ker ∧
      Γ ≤ E ∧
      (∀ γ : Γ, (wallEvenSLInclusion Γ C z ho γ : SL(2, ℝ)) = (γ : SL(2, ℝ))) ∧
      (∀ (A : GL (Fin 2) ℝ), A ∈ G → A.det = 1 → ∀ x ∈ C, A • x ∈ C →
        ∃ γ : Γ, A = Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) ∧
      DiscreteTopology E ∧ IsCancelSMul E ℍ ∧ ProperlyDiscontinuousSMul E ℍ ∧ ProperSMul E ℍ := by
  have ho : z ∈ interior (pieceDomain Δ F z) := by
    rw [pieceDomain_interior_eq_component Δ F z hz]
    exact mem_cutComponent Δ F z hz
  have hi := pieceDomain_invariant Δ F z
  have hc := pieceDomain_closed Δ F z
  have hconv := pieceDomain_geodesicallyConvex Δ F z
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  exact ⟨ho, outside_covered_by_walls _ hc hgeo z ho,
    wallGenerated_chamber_cover _ _ hi hc hconv hgeo z ho,
    wallGenerated_fixed_closed _ _ hi hc hconv hgeo z ho,
    wallEvenSL_image _ _ z ho, wallEvenSL_contains _ _ z ho, wallEvenSLInclusion_matrix _ _ z ho,
    wallGenerated_even_overlap _ _ hi hc hconv hgeo z ho,
    wallEvenSL_discrete _ _ hi hc hconv hgeo z ho,
    wallEvenSL_free _ _ hi hc hconv hgeo z ho,
    (wallEvenSL_proper _ _ hi hc hconv hgeo z ho).1,
    (wallEvenSL_proper _ _ hi hc hconv hgeo z ho).2⟩

end WP.Geometry.HyperbolicModel.FiniteCut
