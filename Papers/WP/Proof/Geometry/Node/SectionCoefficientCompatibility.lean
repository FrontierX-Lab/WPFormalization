import Papers.WP.Proof.Geometry.Node.GeneralMarkedFieldPoint

/-! Original K/L sections commute with coefficient extension. The canonical
fibre iso identifies independently defined original section pullbacks. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralMarkedFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial.Bivariate WP.Geometry.GeneralFibreGlobal WP.Geometry.GeneralFieldFibre
  WP.Geometry.ProjectiveMarkedSmoothing WP.Geometry.ProjectiveZeroMarkedPoints
section Scalar
variable (R : Type*) [Field R] (c : R)
def scalarMark (i : Fin 4) : Spec (CommRingCat.of R) ⟶ ProjectiveScalarFibre.Fibre R c :=
  pullback.lift (ProjectiveScalarFibre.scalarPoint R c ≫ ProjectiveSmoothingSections.fourSections R i)
    (𝟙 _) (by rw [Category.assoc, ProjectiveSmoothingSections.fourSections_base,
      Category.comp_id, Category.id_comp])
@[reassoc] theorem scalarMark_total (i : Fin 4) : scalarMark R c i ≫ ProjectiveScalarFibre.toTotal R c =
    ProjectiveScalarFibre.scalarPoint R c ≫ ProjectiveSmoothingSections.fourSections R i :=
  pullback.lift_fst _ _ _
@[reassoc] theorem scalarMark_ground (i : Fin 4) : scalarMark R c i ≫
    ProjectiveScalarFibre.structureMorphism R c = 𝟙 _ := pullback.lift_snd _ _ _
end Scalar

universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

theorem infinity_evaluation_coefficient : (GeneralFibreGlobal.coefficientMap K L ρ).comp
    (Polynomial.aeval (0 : Polynomial K) : Polynomial (Polynomial K) →ₐ[Polynomial K]
      Polynomial K).toRingHom =
  (Polynomial.aeval (0 : Polynomial L) : Polynomial (Polynomial L) →ₐ[Polynomial L]
    Polynomial L).toRingHom.comp (Polynomial.mapRingHom (GeneralFibreGlobal.coefficientMap K L ρ)) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro p
    change GeneralFibreGlobal.coefficientMap K L ρ
      ((Polynomial.aeval (0 : Polynomial K)) (C p)) =
      (Polynomial.aeval (0 : Polynomial L))
        (Polynomial.map (GeneralFibreGlobal.coefficientMap K L ρ) (C p))
    rw [Polynomial.map_C, Polynomial.aeval_C, Polynomial.aeval_C]
    simp only [Algebra.algebraMap_self_apply]
  · change GeneralFibreGlobal.coefficientMap K L ρ
      ((Polynomial.aeval (0 : Polynomial K)) X) =
      (Polynomial.aeval (0 : Polynomial L))
        (Polynomial.map (GeneralFibreGlobal.coefficientMap K L ρ) X)
    rw [Polynomial.map_X, Polynomial.aeval_X, Polynomial.aeval_X, map_zero]

@[reassoc] theorem infinitySection_coefficient (b : Bool) :
    Spec.map (CommRingCat.ofHom (GeneralFibreGlobal.coefficientMap K L ρ)) ≫
      ProjectiveSmoothingSections.infinitySection K b =
    ProjectiveSmoothingSections.infinitySection L b ≫ GeneralFibreGlobal.totalMap K L ρ := by
  rw [ProjectiveSmoothingSections.infinitySection, ProjectiveSmoothingSections.infinitySection,
    Category.assoc, GeneralFibreGlobal.totalMap_infinity, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (infinity_evaluation_coefficient K L ρ)

theorem moving_evaluation_coefficient (b : Bool) :
    (GeneralFibreGlobal.coefficientMap K L ρ).comp (ProjectiveSmoothingSections.movingPlaneMap K b).toRingHom =
    (ProjectiveSmoothingSections.movingPlaneMap L b).toRingHom.comp
      (GeneralFieldFibre.coefficientPlaneMap K L ρ) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply, GeneralFieldFibre.coefficientPlaneMap_constant]
      change GeneralFibreGlobal.coefficientMap K L ρ
        (ProjectiveSmoothingSections.movingPlaneMap K b (algebraMap K _ a)) =
          ProjectiveSmoothingSections.movingPlaneMap L b
            (algebraMap L _ (GeneralFieldFibre.groundMap K L ρ a))
      rw [AlgHom.commutes, AlgHom.commutes]
      exact Polynomial.map_C _
    · change GeneralFibreGlobal.coefficientMap K L ρ
        (ProjectiveSmoothingSections.movingPlaneMap K b (NodeAlgebra.innerX K)) =
          ProjectiveSmoothingSections.movingPlaneMap L b
            (GeneralFieldFibre.coefficientPlaneMap K L ρ (NodeAlgebra.innerX K))
      rw [GeneralFieldFibre.coefficientPlaneMap_inner, ProjectiveSmoothingSections.movingPlaneMap_x,
        ProjectiveSmoothingSections.movingPlaneMap_x]
      cases b <;> simp [GeneralFibreGlobal.coefficientMap]
  · change GeneralFibreGlobal.coefficientMap K L ρ
      (ProjectiveSmoothingSections.movingPlaneMap K b (NodeAlgebra.outerY K)) =
        ProjectiveSmoothingSections.movingPlaneMap L b
          (GeneralFieldFibre.coefficientPlaneMap K L ρ (NodeAlgebra.outerY K))
    rw [GeneralFieldFibre.coefficientPlaneMap_outer, ProjectiveSmoothingSections.movingPlaneMap_y,
      ProjectiveSmoothingSections.movingPlaneMap_y]
    cases b <;> simp [GeneralFibreGlobal.coefficientMap]

@[reassoc] theorem movingSection_coefficient (b : Bool) :
    Spec.map (CommRingCat.ofHom (GeneralFibreGlobal.coefficientMap K L ρ)) ≫
      ProjectiveSmoothingSections.movingSection K b =
    ProjectiveSmoothingSections.movingSection L b ≫ GeneralFibreGlobal.totalMap K L ρ := by
  change Spec.map _ ≫ (Spec.map (CommRingCat.ofHom
    (ProjectiveSmoothingSections.movingPlaneMap K b).toRingHom) ≫
      ProjectiveZeroFiber.familyZEmbedding K) =
    (Spec.map (CommRingCat.ofHom (ProjectiveSmoothingSections.movingPlaneMap L b).toRingHom) ≫
      ProjectiveZeroFiber.familyZEmbedding L) ≫ _
  rw [Category.assoc, GeneralFibreGlobal.totalMap_z, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (moving_evaluation_coefficient K L ρ b)

@[reassoc] theorem fourSections_coefficient (i : Fin 4) :
    Spec.map (CommRingCat.ofHom (GeneralFibreGlobal.coefficientMap K L ρ)) ≫
      ProjectiveSmoothingSections.fourSections K i =
    ProjectiveSmoothingSections.fourSections L i ≫ GeneralFibreGlobal.totalMap K L ρ := by
  fin_cases i
  · exact infinitySection_coefficient K L ρ false
  · exact infinitySection_coefficient K L ρ true
  · exact movingSection_coefficient K L ρ false
  · exact movingSection_coefficient K L ρ true

@[reassoc] theorem scalarMark_comparison (i : Fin 4) :
    scalarMark L (GeneralFieldFibre.scalarValue K L ρ) i ≫ GeneralFibreGlobal.comparison K L ρ =
      fieldMark K L ρ i := by
  apply pullback.hom_ext
  · change _ ≫ GeneralFieldFibre.toTotal K L ρ = _ ≫ GeneralFieldFibre.toTotal K L ρ
    rw [Category.assoc, GeneralFibreGlobal.comparison_total, scalarMark_total_assoc,
      ← fourSections_coefficient, ← Category.assoc, GeneralFibreGlobal.point_square, fieldMark_total]
  · change _ ≫ GeneralFieldFibre.structureMorphism K L ρ = _ ≫ GeneralFieldFibre.structureMorphism K L ρ
    rw [Category.assoc, GeneralFibreGlobal.comparison_ground, scalarMark_ground, fieldMark_ground]

@[reassoc] theorem fieldMark_fibreIso (i : Fin 4) :
    fieldMark K L ρ i ≫ (GeneralFibreGlobal.fibreIso K L ρ).hom =
      scalarMark L (GeneralFieldFibre.scalarValue K L ρ) i := by
  rw [← scalarMark_comparison K L ρ i]
  change (scalarMark L _ i ≫ (GeneralFibreGlobal.fibreIso K L ρ).inv) ≫
    (GeneralFibreGlobal.fibreIso K L ρ).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem fieldMarks_disjoint (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (Set.range (fieldMark K L ρ i)) (Set.range (fieldMark K L ρ j)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have he := congrArg (fun z => toMarkedFamily K L ρ hc z) hy
  change (fieldMark K L ρ j ≫ toMarkedFamily K L ρ hc) y =
    (fieldMark K L ρ i ≫ toMarkedFamily K L ρ hc) x at he
  rw [fieldMark_toMarkedFamily, fieldMark_toMarkedFamily] at he
  exact Set.disjoint_left.mp (ProjectiveMarkedSmoothing.marks_disjoint K i j hij)
    ⟨openPoint K L ρ hc x, rfl⟩ ⟨openPoint K L ρ hc y, he⟩

theorem fieldMarks_intersection_isEmpty (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)
    (i j : Fin 4) (hij : i ≠ j) : IsEmpty ↑(pullback (C := Scheme)
      (fieldMark K L ρ i) (fieldMark K L ρ j)) :=
  Scheme.isEmpty_pullback _ _ (fieldMarks_disjoint K L ρ hc i j hij)

theorem fieldMark_preimage_infinity (i : Fin 4) : fieldMark K L ρ i ⁻¹ᵁ
    GeneralFieldFibre.infinityOpen K L ρ (ProjectiveMarkedSmoothing.markChart i) = ⊤ := by
  rw [GeneralFieldFibre.infinityOpen, GeneralFieldFibre.chartOpen,
    ← Scheme.Hom.comp_preimage, fieldMark_total, Scheme.Hom.comp_preimage]
  fin_cases i
  · change GeneralFieldFibre.fieldPoint K L ρ ⁻¹ᵁ (ProjectiveSmoothingSections.infinitySection K false ⁻¹ᵁ
      ProjectiveSmoothing.standardChart K 0) = _
    rw [ProjectiveMarkedSmoothing.infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]
  · change GeneralFieldFibre.fieldPoint K L ρ ⁻¹ᵁ (ProjectiveSmoothingSections.infinitySection K true ⁻¹ᵁ
      ProjectiveSmoothing.standardChart K 1) = _
    rw [ProjectiveMarkedSmoothing.infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]
  · change GeneralFieldFibre.fieldPoint K L ρ ⁻¹ᵁ (ProjectiveSmoothingSections.movingSection K false ⁻¹ᵁ
      ProjectiveSmoothing.standardChart K (ProjectiveNodeComponents.killedIndex false)) = _
    rw [ProjectiveMarkedSmoothing.movingSection_preimage_smooth, Scheme.Hom.preimage_top]
  · change GeneralFieldFibre.fieldPoint K L ρ ⁻¹ᵁ (ProjectiveSmoothingSections.movingSection K true ⁻¹ᵁ
      ProjectiveSmoothing.standardChart K (ProjectiveNodeComponents.killedIndex true)) = _
    rw [ProjectiveMarkedSmoothing.movingSection_preimage_smooth, Scheme.Hom.preimage_top]

theorem fieldMark_preimage_smoothOpen (i : Fin 4) :
    fieldMark K L ρ i ⁻¹ᵁ GeneralFibreSmooth.smoothOpen K L ρ = ⊤ := by
  have hle : GeneralFieldFibre.infinityOpen K L ρ (ProjectiveMarkedSmoothing.markChart i) ≤
      GeneralFibreSmooth.smoothOpen K L ρ := by
    rw [← GeneralFieldFibre.polynomialChart_range]
    exact GeneralFibreSmooth.polynomialChart_range_le K L ρ _
  have h := (fieldMark K L ρ i).preimage_mono hle
  rw [fieldMark_preimage_infinity] at h
  exact top_unique h

scoped instance fibre_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (GeneralFieldFibre.structureMorphism K L ρ) := by
  let : LocallyOfFinitePresentation (ProjectiveSmoothing.structureMorphism K) :=
    ProjectiveMarkedSmoothing.original_locallyOfFinitePresentation K
  change LocallyOfFinitePresentation (pullback.snd _ _)
  infer_instance
open scoped WP.Geometry.GeneralMarkedFibre

theorem smoothOpen_le_smoothLocus : GeneralFibreSmooth.smoothOpen K L ρ ≤
    (GeneralFieldFibre.structureMorphism K L ρ).smoothLocus := by
  let : SmoothOfRelativeDimension 1
      ((GeneralFibreSmooth.smoothOpen K L ρ).ι ≫ GeneralFieldFibre.structureMorphism K L ρ) :=
    GeneralFibreSmooth.smoothOpen_relativeDimension_one K L ρ
  let : Smooth ((GeneralFibreSmooth.smoothOpen K L ρ).ι ≫ GeneralFieldFibre.structureMorphism K L ρ) :=
    SmoothOfRelativeDimension.smooth 1 _
  rintro x hx
  let y : GeneralFibreSmooth.smoothOpen K L ρ := ⟨x, hx⟩
  change y ∈ (GeneralFibreSmooth.smoothOpen K L ρ).ι ⁻¹ᵁ
    (GeneralFieldFibre.structureMorphism K L ρ).smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

theorem fieldMark_preimage_smoothLocus (i : Fin 4) : fieldMark K L ρ i ⁻¹ᵁ
    (GeneralFieldFibre.structureMorphism K L ρ).smoothLocus = ⊤ := by
  have h := (fieldMark K L ρ i).preimage_mono (smoothOpen_le_smoothLocus K L ρ)
  rw [fieldMark_preimage_smoothOpen] at h
  exact top_unique h

theorem fieldMark_formallySmooth_stalk (i : Fin 4) (x : Spec (CommRingCat.of L)) :
    ((GeneralFieldFibre.structureMorphism K L ρ).stalkMap (fieldMark K L ρ i x)).hom.FormallySmooth := by
  apply Scheme.Hom.mem_smoothLocus.mp
  change x ∈ fieldMark K L ρ i ⁻¹ᵁ (GeneralFieldFibre.structureMorphism K L ρ).smoothLocus
  rw [fieldMark_preimage_smoothLocus]
  trivial

end WP.Geometry.GeneralMarkedFibre
