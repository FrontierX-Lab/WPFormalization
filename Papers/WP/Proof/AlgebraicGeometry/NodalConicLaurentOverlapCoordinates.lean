import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineNativeDerivedH1

/-! Actual nodal-conic affine overlaps and their original coordinate maps. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
namespace WP.AlgebraicGeometry.NodalH1
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
  WP.Geometry.ProjectiveZeroFiber WP.Geometry.GeneralFieldFibre WP.Geometry.GeneralFibreSmooth
open ProjectiveH1
variable (K : Type u) [Field K]

abbrev infinityChart (b : Bool) := ProjectiveZeroFiber.specialInfinityEmbedding K b
abbrev nodeChart := ProjectiveNode.nodeChartEmbedding K

instance nodeChart_open : IsOpenImmersion (nodeChart K) :=
  ProjectiveNode.nodeChartEmbedding_isOpenImmersion K

def nodeLaurent (b : Bool) : NodeAlgebra.CoordinateRing K →+* LaurentPolynomial K :=
  (lineLaurentPolynomial K false).comp (selectedBranch K b).toRingHom

@[simp] theorem nodeLaurent_x (b : Bool) : nodeLaurent K b (NodeAlgebra.xClass K) =
    if b then 0 else LaurentPolynomial.T (-1) := by
  cases b <;> simp [nodeLaurent, selectedBranch, lineLaurentPolynomial]

@[simp] theorem nodeLaurent_y (b : Bool) : nodeLaurent K b (NodeAlgebra.yClass K) =
    if b then LaurentPolynomial.T (-1) else 0 := by
  cases b <;> simp [nodeLaurent, selectedBranch, lineLaurentPolynomial]

theorem nodeLaurent_ground (b : Bool) (a : K) :
    nodeLaurent K b (algebraMap K (NodeAlgebra.CoordinateRing K) a) =
      algebraMap K (LaurentPolynomial K) a := by
  change lineLaurentPolynomial K false (selectedBranch K b (algebraMap K _ a)) = _
  rw [(selectedBranch K b).commutes]
  change lineLaurentPolynomial K false (C a) = _
  simp [lineLaurentPolynomial]

instance polynomialLaurent_open :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := K)))) :=
  IsOpenImmersion.of_isLocalization (X : Polynomial K)

def conicOverlap (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
    ProjectiveNode.conic K :=
  Spec.map (CommRingCat.ofHom Polynomial.toLaurent) ≫ infinityChart K b

instance conicOverlap_open (b : Bool) : IsOpenImmersion (conicOverlap K b) := by
  dsimp only [conicOverlap, infinityChart]
  infer_instance

@[reassoc] theorem overlap_node_square (b : Bool) :
    Spec.map (CommRingCat.ofHom (nodeLaurent K b)) ≫ nodeChart K = conicOverlap K b := by
  rw [nodeLaurent, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    ← componentMorphism_affineBranch, ← Category.assoc]
  change (Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K false)) ≫
    linePolynomialChart K false) ≫ componentMorphism K b = _
  rw [lineLaurent_square, Category.assoc]
  change Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true)) ≫
    ProjectiveLineInfinity.embedding K ≫ componentMorphism K b = _
  rw [ProjectiveComponentSpecialPoints.infinityEmbedding_component, lineLaurent_positive]
  rfl

theorem nodeChart_range : (nodeChart K).opensRange = ProjectiveNode.zChart K := by
  change (((ProjectiveNode.zChartNodeIso K).inv ≫ (ProjectiveNode.zChart K).ι).opensRange) = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

theorem infinityChart_preimage_z (b : Bool) :
    infinityChart K b ⁻¹ᵁ ProjectiveNode.zChart K = PrimeSpectrum.basicOpen (X : Polynomial K) := by
  change ProjectiveZeroFiber.specialInfinityEmbedding K b ⁻¹ᵁ _ = _
  rw [← ProjectiveComponentSpecialPoints.infinityEmbedding_component,
    Scheme.Hom.comp_preimage, NodeIntersection.component_preimage_z]
  exact ProjectiveLineSpecialPoints.infinityChart_preimage_z K

theorem conicOverlap_range (b : Bool) : (conicOverlap K b).opensRange =
    (infinityChart K b).opensRange ⊓ (nodeChart K).opensRange := by
  change (Spec.map (CommRingCat.ofHom Polynomial.toLaurent) ≫ infinityChart K b).opensRange = _
  rw [Scheme.Hom.opensRange_comp,
    show (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := K)))).opensRange =
      PrimeSpectrum.basicOpen X from GeneralFibreSmooth.laurentToPolynomial_range K,
    ← infinityChart_preimage_z K b,
    Scheme.Hom.image_preimage_eq_opensRange_inf, nodeChart_range]

instance nodeLaurent_open (b : Bool) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (nodeLaurent K b))) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (nodeLaurent K b)) ≫ nodeChart K) := by
    rw [overlap_node_square]
    infer_instance
  exact IsOpenImmersion.of_comp _ (nodeChart K)

theorem conicOverlap_isPullback (b : Bool) :
    IsPullback (Spec.map (CommRingCat.ofHom Polynomial.toLaurent))
      (Spec.map (CommRingCat.ofHom (nodeLaurent K b))) (infinityChart K b) (nodeChart K) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ (overlap_node_square K b).symm
  rw [nodeChart_range, infinityChart_preimage_z]
  exact (GeneralFibreSmooth.laurentToPolynomial_range K).symm

@[reassoc] theorem conicOverlap_ground (b : Bool) : conicOverlap K b ≫
    ProjectiveNode.structureMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))) := by
  rw [conicOverlap, Category.assoc, ProjectiveZeroFiber.specialInfinityEmbedding_base,
    ProjectiveInfinityZero.polynomialGround, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact Polynomial.toLaurent_C a

theorem infinityCharts_disjoint :
    (infinityChart K false).opensRange ⊓ (infinityChart K true).opensRange = ⊥ := by
  rw [ProjectiveZeroFiber.specialInfinityEmbedding_range,
    ProjectiveZeroFiber.specialInfinityEmbedding_range]
  change Proj.basicOpen _ (ProjectiveNode.variableClass K 0) ⊓
    Proj.basicOpen _ (ProjectiveNode.variableClass K 1) = _
  rw [← Proj.basicOpen_mul, ProjectiveNode.x_mul_y, Proj.basicOpen_zero]

theorem conicChartRanges_cover :
    (nodeChart K).opensRange ⊔
      ((infinityChart K false).opensRange ⊔ (infinityChart K true).opensRange) = ⊤ := by
  rw [nodeChart_range, ProjectiveZeroFiber.specialInfinityEmbedding_range,
    ProjectiveZeroFiber.specialInfinityEmbedding_range]
  apply top_unique
  intro x _
  have hx : x ∈ ⨆ i : Fin 3, ProjectiveZeroFiber.specialChart K i := by
    rw [ProjectiveZeroFiber.specialCharts_cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  fin_cases i
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)
  · exact Or.inl hi

theorem overlap_infinity_sections (b : Bool)
    (h : (conicOverlap K b).opensRange ≤ (infinityChart K b).opensRange) :
    (ProjectiveNode.conic K).presheaf.map (homOfLE h).op ≫
      (affineImageSectionsIso (conicOverlap K b)).hom =
        (affineImageSectionsIso (infinityChart K b)).hom ≫
          CommRingCat.ofHom Polynomial.toLaurent :=
  affineImageSectionsIso_naturality_of_eq _ _ _ rfl h

theorem overlap_node_sections (b : Bool)
    (h : (conicOverlap K b).opensRange ≤ (nodeChart K).opensRange) :
    (ProjectiveNode.conic K).presheaf.map (homOfLE h).op ≫
      (affineImageSectionsIso (conicOverlap K b)).hom =
        (affineImageSectionsIso (nodeChart K)).hom ≫ CommRingCat.ofHom (nodeLaurent K b) := by
  exact affineImageSectionsIso_naturality_of_eq _ _ _ (overlap_node_square K b).symm h

variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)

@[reassoc] theorem zero_infinity_comparison
    (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    infinityChart L b ≫ (GeneralFibreGlobal.zeroFibreIso K L ρ h0).inv =
      GeneralFieldFibre.polynomialChart K L ρ b := by
  apply pullback.hom_ext
  · change _ ≫ GeneralFieldFibre.toTotal K L ρ = _ ≫ GeneralFieldFibre.toTotal K L ρ
    rw [Category.assoc, GeneralFibreGlobal.zeroFibreIso_inv_total,
      ← Category.assoc, ProjectiveZeroFiber.specialization_on_infinityChart,
      Category.assoc, GeneralFibreGlobal.totalMap_infinity,
      ← Category.assoc, ProjectiveInfinityZero.evaluationMorphism,
      ← Spec.map_comp, GeneralFieldFibre.polynomialChart_total]
    congr 2
    apply CommRingCat.hom_ext
    have he : (NodeAlgebra.atOrigin L).toRingHom.comp
        (GeneralFibreGlobal.coefficientMap K L ρ) = ρ := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro a
        simp [GeneralFibreGlobal.coefficientMap, GeneralFieldFibre.groundMap,
          NodeAlgebra.atOrigin]
      · simp only [RingHom.comp_apply, GeneralFibreGlobal.coefficientMap,
          Polynomial.coe_mapRingHom, Polynomial.map_X]
        change NodeAlgebra.atOrigin L X = ρ X
        rw [NodeAlgebra.atOrigin_apply, Polynomial.coeff_X_zero]
        exact h0.symm
    change (ProjectiveInfinityZero.evaluation L).comp
      (Polynomial.mapRingHom (GeneralFibreGlobal.coefficientMap K L ρ)) =
        GeneralFieldFibre.coefficientEvaluation K L ρ
    apply RingHom.ext
    intro p
    change (p.map (GeneralFibreGlobal.coefficientMap K L ρ)).map
      (NodeAlgebra.atOrigin L).toRingHom = p.map ρ
    rw [Polynomial.map_map]
    exact congrArg (fun f => Polynomial.map f p) he
  · change _ ≫ GeneralFieldFibre.structureMorphism K L ρ =
      _ ≫ GeneralFieldFibre.structureMorphism K L ρ
    rw [Category.assoc, GeneralFibreGlobal.zeroFibreIso_inv_ground,
      ProjectiveZeroFiber.specialInfinityEmbedding_base, GeneralFieldFibre.polynomialChart_ground]
    rfl

@[reassoc] theorem zero_laurentToZ_node
    (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    GeneralFibreSmooth.laurentToZ K L ρ b ≫ (GeneralFieldFibre.zChartNodeIso K L ρ h0).hom =
      Spec.map (CommRingCat.ofHom (nodeLaurent L b)) := by
  apply (cancel_mono (GeneralFieldFibre.zChartNodeIso K L ρ h0).inv).mp
  apply (cancel_mono (GeneralFieldFibre.zToFibre K L ρ)).mp
  apply (cancel_mono (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [GeneralFibreSmooth.laurentToZ_fac_assoc]
  have hz := GeneralMarkedFibre.zeroNodeEmbedding_zeroIso K L ρ h0
  dsimp only [GeneralMarkedFibre.zeroNodeEmbedding] at hz
  rw [Category.assoc] at hz
  rw [hz, overlap_node_square]
  rw [GeneralFibreSmooth.laurentChart, Category.assoc,
    ← zero_infinity_comparison K L ρ h0 b, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

end WP.AlgebraicGeometry.NodalH1
