import Papers.WP.Proof.Geometry.Node.GeneralFibreInfinityComparison

/-! The same comparison on the true tensor Z-chart and the resulting global
iso of the literal arbitrary-field fibre with the original scalar fibre. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralFibreGlobal
open Polynomial AlgebraicGeometry HomogeneousLocalization CategoryTheory CategoryTheory.Limits
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
  WP.Geometry.GeneralFieldFibre WP.Geometry.NodeBaseChange
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

theorem chartMap_zCoordinate (i : Fin 3) :
    chartMap K L ρ 2 (ProjectiveSmoothing.chartCoordinate K i) =
      ProjectiveSmoothing.chartCoordinate L i := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (quotientMap K L ρ (ProjectiveSmoothing.variableClass K i))
    ⟨quotientMap K L ρ (ProjectiveSmoothing.variableClass K 2 ^ 1), _⟩ = _
  simp only [map_pow, quotientMap_variable]
  rfl

theorem zMap_plane :
    (ProjectiveSmoothing.chartAffineEquiv L).toRingHom.comp (chartMap K L ρ 2) =
      (GeneralFieldFibre.coefficientPlaneMap K L ρ).comp
        (ProjectiveSmoothing.chartAffineEquiv K).toRingHom := by
  let e := (ProjectiveSmoothing.chartAffineEquiv K).toRingEquiv
  let h := ((ProjectiveSmoothing.chartAffineEquiv L).toRingHom.comp
    (chartMap K L ρ 2)).comp e.symm.toRingHom
  have hx : e.symm (NodeAlgebra.innerX K) = ProjectiveSmoothing.chartCoordinate K 0 := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact (ProjectiveSmoothing.chartAffineEquiv_x K).symm
  have hy : e.symm (NodeAlgebra.outerY K) = ProjectiveSmoothing.chartCoordinate K 1 := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact (ProjectiveSmoothing.chartAffineEquiv_y K).symm
  have hh : h = GeneralFieldFibre.coefficientPlaneMap K L ρ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro a
        have hc : e.symm (C (C a)) = ProjectiveZeroFiber.familyChartGround K 2 (C a) := by
          apply e.injective
          rw [RingEquiv.apply_symm_apply]
          have h := (ProjectiveSmoothing.chartAffineEquiv K).commutes (C a)
          change e (ProjectiveZeroFiber.familyChartGround K 2 (C a)) =
            NodeSmoothing.parameterMap K (C a) at h
          exact (h.trans ((NodeSmoothing.parameterMap K).commutes a)).symm
        change ProjectiveSmoothing.chartAffineEquiv L (chartMap K L ρ 2 (e.symm (C (C a)))) = _
        rw [hc, chartMap_ground]
        rw [show coefficientMap K L ρ (C a) = C (GeneralFieldFibre.groundMap K L ρ a)
          from Polynomial.map_C _]
        simp only [RingHom.comp_apply]
        rw [GeneralFieldFibre.coefficientPlaneMap_constant]
        have h := (ProjectiveSmoothing.chartAffineEquiv L).commutes
          (C (GeneralFieldFibre.groundMap K L ρ a))
        change ProjectiveSmoothing.chartAffineEquiv L
          (ProjectiveZeroFiber.familyChartGround L 2 (C (GeneralFieldFibre.groundMap K L ρ a))) =
            NodeSmoothing.parameterMap L (C (GeneralFieldFibre.groundMap K L ρ a)) at h
        exact h.trans ((NodeSmoothing.parameterMap L).commutes _)
      · change ProjectiveSmoothing.chartAffineEquiv L
          (chartMap K L ρ 2 (e.symm (NodeAlgebra.innerX K))) = _
        rw [hx, chartMap_zCoordinate, ProjectiveSmoothing.chartAffineEquiv_x]
        exact (GeneralFieldFibre.coefficientPlaneMap_inner K L ρ).symm
    · change ProjectiveSmoothing.chartAffineEquiv L
        (chartMap K L ρ 2 (e.symm (NodeAlgebra.outerY K))) = _
      rw [hy, chartMap_zCoordinate, ProjectiveSmoothing.chartAffineEquiv_y]
      exact (GeneralFieldFibre.coefficientPlaneMap_outer K L ρ).symm
  apply RingHom.ext
  intro a
  have ha := RingHom.congr_fun hh (e a)
  change ProjectiveSmoothing.chartAffineEquiv L
    (chartMap K L ρ 2 (e.symm (e a))) = GeneralFieldFibre.coefficientPlaneMap K L ρ (e a) at ha
  rw [RingEquiv.symm_apply_apply] at ha
  exact ha

@[reassoc] theorem totalMap_z : ProjectiveZeroFiber.familyZEmbedding L ≫ totalMap K L ρ =
    Spec.map (CommRingCat.ofHom (GeneralFieldFibre.coefficientPlaneMap K L ρ)) ≫
      ProjectiveZeroFiber.familyZEmbedding K := by
  change (Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv L).toRingHom) ≫
    Proj.awayι (ProjectiveSmoothing.grading L) (ProjectiveSmoothing.variableClass L 2)
      (ProjectiveSmoothing.variableClass_degree_one L 2) Nat.zero_lt_one) ≫ _ =
    Spec.map _ ≫ (Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv K).toRingHom) ≫
      Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K 2)
        (ProjectiveSmoothing.variableClass_degree_one K 2) Nat.zero_lt_one)
  rw [Category.assoc, chartMap_square, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (zMap_plane K L ρ)

def scalarQuotientEquiv :
    GeneralFieldFibre.AffineQuotient L L (scalarEvaluation K L ρ) ≃ₐ[L]
      GeneralFieldFibre.AffineQuotient K L ρ :=
  Ideal.quotientEquivAlgOfEq L (by
    congr 1
    exact Polynomial.aeval_X _)

@[simp] theorem scalarQuotientEquiv_mk (f : L[X][Y]) :
    scalarQuotientEquiv K L ρ
      (Ideal.Quotient.mk (Hyperbola.equationIdeal L
        (GeneralFieldFibre.scalarValue L L (scalarEvaluation K L ρ))) f) =
    Ideal.Quotient.mk (Hyperbola.equationIdeal L (GeneralFieldFibre.scalarValue K L ρ)) f :=
  Ideal.quotientEquivAlgOfEq_mk _ _ _

theorem scalarQuotientMap_plane :
    ((scalarQuotientEquiv K L ρ).toRingHom.comp
      (GeneralFieldFibre.affineQuotientMap L L (scalarEvaluation K L ρ))).comp
        (GeneralFieldFibre.coefficientPlaneMap K L ρ) = GeneralFieldFibre.affineQuotientMap K L ρ := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply, GeneralFieldFibre.coefficientPlaneMap_constant,
        GeneralFieldFibre.affineQuotientMap_constant]
      change scalarQuotientEquiv K L ρ (algebraMap L _
        (GeneralFieldFibre.groundMap L L (scalarEvaluation K L ρ)
          (GeneralFieldFibre.groundMap K L ρ a))) = _
      rw [AlgEquiv.commutes]
      change algebraMap L _ ((Polynomial.aeval _ : Polynomial L →ₐ[L] L) (C _)) = _
      rw [Polynomial.aeval_C]
      simp only [Algebra.algebraMap_self_apply]
    · change scalarQuotientEquiv K L ρ
        (GeneralFieldFibre.affineQuotientMap L L (scalarEvaluation K L ρ)
          (GeneralFieldFibre.coefficientPlaneMap K L ρ (NodeAlgebra.innerX K))) =
        GeneralFieldFibre.affineQuotientMap K L ρ (NodeAlgebra.innerX K)
      simp only [GeneralFieldFibre.coefficientPlaneMap_inner,
        GeneralFieldFibre.affineQuotientMap_inner, scalarQuotientEquiv_mk]
  · change scalarQuotientEquiv K L ρ
      (GeneralFieldFibre.affineQuotientMap L L (scalarEvaluation K L ρ)
        (GeneralFieldFibre.coefficientPlaneMap K L ρ (NodeAlgebra.outerY K))) =
      GeneralFieldFibre.affineQuotientMap K L ρ (NodeAlgebra.outerY K)
    simp only [GeneralFieldFibre.coefficientPlaneMap_outer,
      GeneralFieldFibre.affineQuotientMap_outer, scalarQuotientEquiv_mk]

def scalarQuotientChart : Spec (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ)) ⟶
    ProjectiveScalarFibre.Fibre L (GeneralFieldFibre.scalarValue K L ρ) :=
  Spec.map (CommRingCat.ofHom (scalarQuotientEquiv K L ρ).toRingHom) ≫
    GeneralFieldFibre.quotientChart L L (scalarEvaluation K L ρ)

scoped instance scalarQuotientSpec_iso :
    IsIso (Spec.map (CommRingCat.ofHom (scalarQuotientEquiv K L ρ).toRingHom)) := by
  change IsIso (Scheme.Spec.mapIso (scalarQuotientEquiv K L ρ).symm.toRingEquiv.toCommRingCatIso.op).inv
  infer_instance
open scoped WP.Geometry.GeneralFibreGlobal
scoped instance scalarQuotientChart_open : IsOpenImmersion (scalarQuotientChart K L ρ) := by
  dsimp only [scalarQuotientChart]
  infer_instance
open scoped WP.Geometry.GeneralFibreGlobal

theorem scalarQuotientGround_map :
    CommRingCat.ofHom (algebraMap L (GeneralFieldFibre.AffineQuotient L L (scalarEvaluation K L ρ))) ≫
      CommRingCat.ofHom (scalarQuotientEquiv K L ρ).toRingHom =
        CommRingCat.ofHom (algebraMap L (GeneralFieldFibre.AffineQuotient K L ρ)) :=
  CommRingCat.hom_ext ((scalarQuotientEquiv K L ρ).toAlgHom.comp_algebraMap)

@[reassoc] theorem scalarQuotientChart_ground : scalarQuotientChart K L ρ ≫
    ProjectiveScalarFibre.structureMorphism L _ =
      Spec.map (CommRingCat.ofHom (algebraMap L (GeneralFieldFibre.AffineQuotient K L ρ))) := by
  have hchart : GeneralFieldFibre.quotientChart L L (scalarEvaluation K L ρ) ≫
      ProjectiveScalarFibre.structureMorphism L (GeneralFieldFibre.scalarValue K L ρ) =
        Spec.map (CommRingCat.ofHom (algebraMap L
          (GeneralFieldFibre.AffineQuotient L L (scalarEvaluation K L ρ)))) :=
    GeneralFieldFibre.quotientChart_ground L L (scalarEvaluation K L ρ)
  rw [scalarQuotientChart, Category.assoc, hchart, ← Spec.map_comp, scalarQuotientGround_map]

@[reassoc] theorem scalarQuotientChart_total : scalarQuotientChart K L ρ ≫
    ProjectiveScalarFibre.toTotal L _ = Spec.map (CommRingCat.ofHom
      ((scalarQuotientEquiv K L ρ).toRingHom.comp
        (GeneralFieldFibre.affineQuotientMap L L (scalarEvaluation K L ρ)))) ≫
          ProjectiveZeroFiber.familyZEmbedding L := by
  have hchart : GeneralFieldFibre.quotientChart L L (scalarEvaluation K L ρ) ≫
      ProjectiveScalarFibre.toTotal L (GeneralFieldFibre.scalarValue K L ρ) =
        Spec.map (CommRingCat.ofHom (GeneralFieldFibre.affineQuotientMap L L
          (scalarEvaluation K L ρ))) ≫ ProjectiveZeroFiber.familyZEmbedding L :=
    GeneralFieldFibre.quotientChart_total L L (scalarEvaluation K L ρ)
  rw [scalarQuotientChart, Category.assoc, hchart, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem scalarQuotientMap_plane_cat :
    CommRingCat.ofHom (GeneralFieldFibre.coefficientPlaneMap K L ρ) ≫
      CommRingCat.ofHom ((scalarQuotientEquiv K L ρ).toRingHom.comp
        (GeneralFieldFibre.affineQuotientMap L L (scalarEvaluation K L ρ))) =
          CommRingCat.ofHom (GeneralFieldFibre.affineQuotientMap K L ρ) :=
  CommRingCat.hom_ext (scalarQuotientMap_plane K L ρ)

@[reassoc] theorem comparison_z : scalarQuotientChart K L ρ ≫ comparison K L ρ =
    GeneralFieldFibre.quotientChart K L ρ := by
  apply pullback.hom_ext
  · change _ ≫ GeneralFieldFibre.toTotal K L ρ = _ ≫ GeneralFieldFibre.toTotal K L ρ
    rw [Category.assoc, comparison_total, scalarQuotientChart_total_assoc, totalMap_z,
      ← Category.assoc, ← Spec.map_comp, scalarQuotientMap_plane_cat,
      GeneralFieldFibre.quotientChart_total]
  · change _ ≫ GeneralFieldFibre.structureMorphism K L ρ =
      _ ≫ GeneralFieldFibre.structureMorphism K L ρ
    rw [Category.assoc, comparison_ground, scalarQuotientChart_ground,
      GeneralFieldFibre.quotientChart_ground]

theorem scalarQuotientChart_range : (scalarQuotientChart K L ρ).opensRange =
    GeneralFieldFibre.chartOpen L L (scalarEvaluation K L ρ) 2 := by
  change (Spec.map _ ≫ GeneralFieldFibre.quotientChart L L (scalarEvaluation K L ρ)).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, GeneralFieldFibre.quotientChart_range]

theorem comparisonZ_isPullback : IsPullback (scalarQuotientChart K L ρ)
    (𝟙 (Spec (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))))
      (comparison K L ρ) (GeneralFieldFibre.quotientChart K L ρ) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ (by rw [comparison_z, Category.id_comp])
  rw [GeneralFieldFibre.quotientChart_range, scalarQuotientChart_range, comparison_preimage]

theorem comparison_restrict_z_isIso :
    IsIso (comparison K L ρ ∣_ GeneralFieldFibre.chartOpen K L ρ 2) := by
  have hlocal : IsIso (pullback.snd (comparison K L ρ) (GeneralFieldFibre.quotientChart K L ρ)) := by
    rw [← (comparisonZ_isPullback K L ρ).isoPullback_inv_snd]
    infer_instance
  have h : (MorphismProperty.isomorphisms Scheme)
      (comparison K L ρ ∣_ (GeneralFieldFibre.quotientChart K L ρ).opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (morphismRestrictOpensRange (comparison K L ρ) (GeneralFieldFibre.quotientChart K L ρ))).mpr hlocal
  rw [GeneralFieldFibre.quotientChart_range] at h
  exact h

theorem comparison_isIso : IsIso (comparison K L ρ) := by
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) (f := comparison K L ρ)
    (GeneralFieldFibre.chartOpen K L ρ) (GeneralFieldFibre.chartOpens_cover K L ρ)).mpr
  intro i
  fin_cases i
  · exact comparison_restrict_infinity_isIso K L ρ false
  · exact comparison_restrict_infinity_isIso K L ρ true
  · exact comparison_restrict_z_isIso K L ρ

scoped instance comparisonIsoInstance : IsIso (comparison K L ρ) := comparison_isIso K L ρ
open scoped WP.Geometry.GeneralFibreGlobal

def fibreIso : GeneralFieldFibre.Fibre K L ρ ≅
    ProjectiveScalarFibre.Fibre L (GeneralFieldFibre.scalarValue K L ρ) := (asIso (comparison K L ρ)).symm

@[reassoc] theorem fibreIso_inv_total : (fibreIso K L ρ).inv ≫ GeneralFieldFibre.toTotal K L ρ =
    ProjectiveScalarFibre.toTotal L _ ≫ totalMap K L ρ := comparison_total K L ρ
@[reassoc] theorem fibreIso_inv_ground : (fibreIso K L ρ).inv ≫
    GeneralFieldFibre.structureMorphism K L ρ = ProjectiveScalarFibre.structureMorphism L _ :=
  comparison_ground K L ρ
@[reassoc] theorem fibreIso_hom_total : (fibreIso K L ρ).hom ≫
    ProjectiveScalarFibre.toTotal L _ ≫ totalMap K L ρ = GeneralFieldFibre.toTotal K L ρ := by
  rw [← fibreIso_inv_total, Iso.hom_inv_id_assoc]
@[reassoc] theorem fibreIso_hom_ground : (fibreIso K L ρ).hom ≫
    ProjectiveScalarFibre.structureMorphism L _ = GeneralFieldFibre.structureMorphism K L ρ := by
  rw [← fibreIso_inv_ground, Iso.hom_inv_id_assoc]
@[reassoc] theorem fibreIso_hom_K : (fibreIso K L ρ).hom ≫ ProjectiveScalarFibre.toTotal L _ ≫
    ProjectiveSmoothing.groundMorphism L ≫
      Spec.map (CommRingCat.ofHom (GeneralFieldFibre.groundMap K L ρ)) =
        GeneralFieldFibre.toTotal K L ρ ≫ ProjectiveSmoothing.groundMorphism K := by
  rw [ProjectiveScalarFibre.ground_square_assoc, fibreIso_hom_ground_assoc,
    GeneralFieldFibre.ground_square]

end WP.Geometry.GeneralFibreGlobal
