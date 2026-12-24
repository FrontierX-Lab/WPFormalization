import Papers.WP.Proof.Geometry.Node.ProjectiveNodeComponentCover

/-! The actual P¹ standard chart is the affine line. The two projective
component maps restrict to the unchanged affine node branch maps. -/
noncomputable section
namespace WP.Geometry.ProjectiveNodeComponents
open AlgebraicGeometry CategoryTheory Polynomial HomogeneousLocalization
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents

variable (K : Type*) [CommRing K]

abbrev LineChart := HomogeneousLocalization.Away (lineGrading K) (MvPolynomial.X 1)
theorem lineZDegree : MvPolynomial.X (1 : Fin 2) ∈ lineGrading K 1 :=
  MvPolynomial.isHomogeneous_X K 1

def lineGround : K →+* LineChart K :=
  (HomogeneousLocalization.fromZeroRingHom (lineGrading K) _).comp
    (algebraMap K (lineGrading K 0))
scoped instance lineChartAlgebra : Algebra K (LineChart K) := (lineGround K).toAlgebra
open scoped WP.Geometry.ProjectiveNodeComponents

def lineCoordinate : LineChart K :=
  HomogeneousLocalization.Away.mk (lineGrading K) (lineZDegree K) 1 (MvPolynomial.X 0)
    (by simpa using MvPolynomial.isHomogeneous_X K (0 : Fin 2))

def chartProjection (b : Bool) : ProjectiveNode.ChartRing K →+* LineChart K :=
  HomogeneousLocalization.map (projectionGraded K b)
    (P := Submonoid.powers (ProjectiveNode.variableClass K 2))
    (Q := Submonoid.powers (MvPolynomial.X (1 : Fin 2))) (by
    rintro a ⟨n, rfl⟩
    change (projectionGraded K b) (ProjectiveNode.variableClass K 2 ^ n) ∈
      Submonoid.powers (MvPolynomial.X (1 : Fin 2))
    refine ⟨n, ?_⟩
    rw [map_pow]
    exact congrArg (fun a => a ^ n) (componentProjection_z K b).symm)

def chartSection (b : Bool) : LineChart K →+* ProjectiveNode.ChartRing K :=
  HomogeneousLocalization.map (sectionGraded K b)
    (P := Submonoid.powers (MvPolynomial.X (1 : Fin 2)))
    (Q := Submonoid.powers (ProjectiveNode.variableClass K 2)) (by
    rintro a ⟨n, rfl⟩
    change (sectionGraded K b) (MvPolynomial.X 1 ^ n) ∈
      Submonoid.powers (ProjectiveNode.variableClass K 2)
    refine ⟨n, ?_⟩
    rw [map_pow]
    exact congrArg (fun a => a ^ n) (componentSection_X K b 1).symm)

theorem chartProjection_section (b : Bool) (a : LineChart K) :
    chartProjection K b (chartSection K b a) = a := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective a
  apply HomogeneousLocalization.val_injective
  change Localization.mk ((projectionGraded K b) (sectionGraded K b c.num))
    ⟨(projectionGraded K b) (sectionGraded K b c.den), _⟩ =
      Localization.mk (c.num : LineAmbient K) ⟨(c.den : LineAmbient K), _⟩
  simp only [projectionGraded_section]

theorem chartProjection_surjective (b : Bool) : Function.Surjective (chartProjection K b) :=
  fun a => ⟨chartSection K b a, chartProjection_section K b a⟩

theorem chartProjection_ground (b : Bool) (c : K) :
    chartProjection K b (algebraMap K (ProjectiveNode.ChartRing K) c) =
      algebraMap K (LineChart K) c := by
  change chartProjection K b (HomogeneousLocalization.Away.mk (ProjectiveNode.grading K)
    (ProjectiveNode.variableClass_degree_one K 2) 0
      (algebraMap K (ProjectiveNode.CoordinateRing K) c)
      (SetLike.algebraMap_mem_graded (ProjectiveNode.grading K) c)) =
    HomogeneousLocalization.Away.mk (lineGrading K) (lineZDegree K) 0
      (algebraMap K (LineAmbient K) c) (SetLike.algebraMap_mem_graded (lineGrading K) c)
  apply HomogeneousLocalization.val_injective
  change Localization.mk (componentProjection K b
      (algebraMap K (ProjectiveNode.CoordinateRing K) c))
    ⟨componentProjection K b (ProjectiveNode.variableClass K 2 ^ 0), _⟩ = _
  simp only [pow_zero, map_one, AlgHom.commutes, HomogeneousLocalization.Away.val_mk]

def chartProjectionAlgHom (b : Bool) : ProjectiveNode.ChartRing K →ₐ[K] LineChart K where
  __ := chartProjection K b
  commutes' := chartProjection_ground K b

@[simp] theorem chartProjection_coordinate (b : Bool) (i : Fin 3) :
    chartProjection K b (ProjectiveNode.chartCoordinate K i) =
      HomogeneousLocalization.Away.mk (lineGrading K) (lineZDegree K) 1
        (componentVariables K b i) (by
          change (componentVariables K b i).IsHomogeneous (1 • (1 : ℕ))
          have := (projectionGraded K b).map_mem (ProjectiveNode.variableClass_degree_one K i)
          change componentProjection K b (ProjectiveNode.variableClass K i) ∈ lineGrading K 1
            at this
          rw [componentProjection_variable] at this
          change (componentVariables K b i).IsHomogeneous 1 at this
          simpa only [one_smul] using this) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (componentProjection K b (ProjectiveNode.variableClass K i))
    ⟨componentProjection K b (ProjectiveNode.variableClass K 2 ^ 1), _⟩ = _
  simp only [componentProjection_variable, map_pow, HomogeneousLocalization.Away.val_mk]
  rfl

def polynomialToLineChart : K[X] →ₐ[K] LineChart K := Polynomial.aeval (lineCoordinate K)

def lineEvaluation : LineAmbient K →ₐ[K] K[X] := MvPolynomial.aeval ![X, 1]

def lineChartEvaluation : LineChart K →+* K[X] :=
  (Localization.awayLift (lineEvaluation K).toRingHom (MvPolynomial.X 1)
    (by simp [lineEvaluation])).comp
      (algebraMap (LineChart K) (Localization.Away (MvPolynomial.X (1 : Fin 2))))

theorem lineChartEvaluation_mk (n : ℕ) (p : LineAmbient K)
    (hp : p ∈ lineGrading K (n • (1 : ℕ))) :
    lineChartEvaluation K (HomogeneousLocalization.Away.mk (lineGrading K)
      (lineZDegree K) n p hp) = lineEvaluation K p := by
  change Localization.awayLift (lineEvaluation K).toRingHom (MvPolynomial.X 1)
    (by simp [lineEvaluation])
    (Localization.mk p ⟨MvPolynomial.X 1 ^ n, n, rfl⟩) = (lineEvaluation K).toRingHom p
  have hv : (lineEvaluation K).toRingHom (MvPolynomial.X 1) * 1 = 1 := by
    simp [lineEvaluation]
  simpa only [one_pow, mul_one] using
    Localization.awayLift_mk (lineEvaluation K).toRingHom (MvPolynomial.X 1) p 1 hv n

theorem lineChartEvaluation_ground (c : K) :
    lineChartEvaluation K (algebraMap K (LineChart K) c) = algebraMap K K[X] c := by
  change lineChartEvaluation K (HomogeneousLocalization.Away.mk (lineGrading K)
    (lineZDegree K) 0 (algebraMap K (LineAmbient K) c)
      (SetLike.algebraMap_mem_graded (lineGrading K) c)) = _
  rw [lineChartEvaluation_mk]
  exact (lineEvaluation K).commutes c

def lineChartEvaluationAlgHom : LineChart K →ₐ[K] K[X] where
  __ := lineChartEvaluation K
  commutes' := lineChartEvaluation_ground K

@[simp] theorem lineChartEvaluation_coordinate :
    lineChartEvaluation K (lineCoordinate K) = X := by
  rw [lineCoordinate, lineChartEvaluation_mk]
  simp [lineEvaluation]

theorem lineChartEvaluation_polynomial (p : K[X]) :
    lineChartEvaluation K (polynomialToLineChart K p) = p := by
  have hh : (lineChartEvaluationAlgHom K).comp (polynomialToLineChart K) = AlgHom.id K _ := by
    apply Polynomial.algHom_ext
    change lineChartEvaluation K (Polynomial.aeval (lineCoordinate K) X) = X
    rw [Polynomial.aeval_X]
    exact lineChartEvaluation_coordinate K
  exact AlgHom.congr_fun hh p

variable [IsDomain K]

def selectedBranch (b : Bool) : NodeAlgebra.CoordinateRing K →ₐ[K] K[X] :=
  if b then NodeAlgebra.rightBranch K else NodeAlgebra.leftBranch K

theorem chartProjection_nodeToChart (b : Bool) (a : NodeAlgebra.CoordinateRing K) :
    chartProjection K b (ProjectiveNode.nodeToChart K a) =
      polynomialToLineChart K (selectedBranch K b a) := by
  have hh : ((chartProjectionAlgHom K b).comp (ProjectiveNode.nodeToChart K)).comp
      (Ideal.Quotient.mkₐ K (NodeAlgebra.nodeIdeal K)) =
      ((polynomialToLineChart K).comp (selectedBranch K b)).comp
        (Ideal.Quotient.mkₐ K (NodeAlgebra.nodeIdeal K)) := by
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro c
        change chartProjection K b (ProjectiveNode.nodeToChart K
          (algebraMap K (NodeAlgebra.CoordinateRing K) c)) = _
        rw [AlgHom.commutes, chartProjection_ground]
        change algebraMap K (LineChart K) c = polynomialToLineChart K
          (selectedBranch K b (algebraMap K (NodeAlgebra.CoordinateRing K) c))
        rw [AlgHom.commutes, AlgHom.commutes]
      · change chartProjection K b (ProjectiveNode.nodeToChart K (NodeAlgebra.xClass K)) =
          polynomialToLineChart K (selectedBranch K b (NodeAlgebra.xClass K))
        rw [ProjectiveNode.nodeToChart_x, chartProjection_coordinate]
        have hz : HomogeneousLocalization.Away.mk (lineGrading K) (lineZDegree K) 1
            (0 : LineAmbient K) (zero_mem _) = 0 := by
          apply HomogeneousLocalization.val_injective
          simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
            Localization.mk_zero]
        cases b <;> simp [selectedBranch, componentVariables, polynomialToLineChart,
          lineCoordinate, hz]
    · change chartProjection K b (ProjectiveNode.nodeToChart K (NodeAlgebra.yClass K)) =
        polynomialToLineChart K (selectedBranch K b (NodeAlgebra.yClass K))
      rw [ProjectiveNode.nodeToChart_y, chartProjection_coordinate]
      have hz : HomogeneousLocalization.Away.mk (lineGrading K) (lineZDegree K) 1
          (0 : LineAmbient K) (zero_mem _) = 0 := by
        apply HomogeneousLocalization.val_injective
        simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
          Localization.mk_zero]
      cases b <;> simp [selectedBranch, componentVariables, polynomialToLineChart,
        lineCoordinate, hz]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (NodeAlgebra.nodeIdeal K) a
  exact AlgHom.congr_fun hh p


theorem polynomial_lineChartEvaluation (a : LineChart K) :
    polynomialToLineChart K (lineChartEvaluation K a) = a := by
  obtain ⟨c, rfl⟩ := chartProjection_surjective K false a
  rw [← ProjectiveNode.nodeToChart_chartToNode K c, chartProjection_nodeToChart,
    lineChartEvaluation_polynomial]

def lineChartEquiv : LineChart K ≃ₐ[K] K[X] where
  __ := lineChartEvaluationAlgHom K
  invFun := polynomialToLineChart K
  left_inv := polynomial_lineChartEvaluation K
  right_inv := lineChartEvaluation_polynomial K

theorem lineChartEquiv_projection (b : Bool) (a : ProjectiveNode.ChartRing K) :
    lineChartEquiv K (chartProjection K b a) =
      selectedBranch K b (ProjectiveNode.chartNodeEquiv K a) := by
  rw [← ProjectiveNode.nodeToChart_chartToNode K a, chartProjection_nodeToChart]
  change lineChartEvaluation K (polynomialToLineChart K _) = _
  rw [lineChartEvaluation_polynomial]
  change selectedBranch K b (ProjectiveNode.chartToNode K a) =
    selectedBranch K b (ProjectiveNode.chartToNode K
      (ProjectiveNode.nodeToChart K (ProjectiveNode.chartToNode K a)))
  rw [ProjectiveNode.chartToNode_nodeToChart]

def lineZChart : (projectiveLine K).Opens := Proj.basicOpen (lineGrading K) (MvPolynomial.X 1)

def lineZChartIso : (lineZChart K).toScheme ≅ Spec (CommRingCat.of K[X]) :=
  Proj.basicOpenIsoSpec (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one ≪≫
    Scheme.Spec.mapIso (lineChartEquiv K).symm.toRingEquiv.toCommRingCatIso.op

def lineChartEmbedding : Spec (CommRingCat.of K[X]) ⟶ projectiveLine K :=
  (lineZChartIso K).inv ≫ (lineZChart K).ι

theorem lineChartEmbedding_isOpenImmersion : IsOpenImmersion (lineChartEmbedding K) := by
  dsimp only [lineChartEmbedding]
  infer_instance


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [IsDomain K] in
theorem chartProjection_square (b : Bool) :
    Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one ≫
      componentMorphism K b = Spec.map (CommRingCat.ofHom (chartProjection K b)) ≫
        Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K 2)
          (ProjectiveNode.variableClass_degree_one K 2) Nat.zero_lt_one := by
  have h := Proj.awayι_comp_map (projectionGraded K b) (component_relevant K b)
    Nat.zero_lt_one (ProjectiveNode.variableClass K 2) (ProjectiveNode.variableClass_degree_one K 2)
  have hz : (projectionGraded K b) (ProjectiveNode.variableClass K 2) = MvPolynomial.X 1 :=
    componentProjection_z K b
  have natural (t : LineAmbient K)
      (ht : (projectionGraded K b) (ProjectiveNode.variableClass K 2) = t) :
      Proj.awayι (lineGrading K) t
        (ht ▸ (projectionGraded K b).map_mem (ProjectiveNode.variableClass_degree_one K 2))
          Nat.zero_lt_one ≫ componentMorphism K b =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (projectionGraded K b)
        (P := Submonoid.powers (ProjectiveNode.variableClass K 2))
        (Q := Submonoid.powers t) (by
          rintro a ⟨n, rfl⟩
          refine ⟨n, ?_⟩
          rw [map_pow, ht]))) ≫
        Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K 2)
          (ProjectiveNode.variableClass_degree_one K 2) Nat.zero_lt_one := by
    subst t
    exact h
  exact natural _ hz


set_option backward.isDefEq.respectTransparency false in
theorem componentMorphism_affineBranch (b : Bool) :
    lineChartEmbedding K ≫ componentMorphism K b =
      Spec.map (CommRingCat.ofHom (selectedBranch K b).toRingHom) ≫
        ProjectiveNode.nodeChartEmbedding K := by
  change (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
    Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one) ≫ _ =
      Spec.map (CommRingCat.ofHom (selectedBranch K b).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (ProjectiveNode.chartNodeEquiv K).toRingHom) ≫
          Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K 2)
            (ProjectiveNode.variableClass_degree_one K 2) Nat.zero_lt_one)
  rw [Category.assoc, chartProjection_square, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact lineChartEquiv_projection K b a

def nodeSection : Spec (CommRingCat.of K) ⟶ ProjectiveNode.conic K :=
  Spec.map (CommRingCat.ofHom (NodeAlgebra.nodeResidue K).toRingHom) ≫
    ProjectiveNode.nodeChartEmbedding K

theorem lineOrigin_maps (b : Bool) :
    Spec.map (CommRingCat.ofHom (NodeAlgebra.atOrigin K).toRingHom) ≫
      lineChartEmbedding K ≫ componentMorphism K b = nodeSection K := by
  rw [componentMorphism_affineBranch, ← Category.assoc, ← Spec.map_comp]
  unfold nodeSection
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  cases b
  · rfl
  · exact (NodeAlgebra.nodeResidue_eq_right K a).symm

def complexComponentMorphism (b : Bool) : projectiveLine ℂ ⟶ ProjectiveNode.complexConic :=
  componentMorphism ℂ b

theorem complexComponent_isClosedImmersion (b : Bool) :
    IsClosedImmersion (complexComponentMorphism b) := componentMorphism_isClosedImmersion ℂ b

end WP.Geometry.ProjectiveNodeComponents
