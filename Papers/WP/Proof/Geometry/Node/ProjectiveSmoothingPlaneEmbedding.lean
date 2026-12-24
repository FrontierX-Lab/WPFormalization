import Papers.WP.Proof.Geometry.Node.SurjectiveGradedProjClosedImmersion
import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingGlobalFlat

/-! The original conic smoothing is closed in the actual projective plane over K[T]. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveConicO1
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open scoped WP.Geometry.ProjectiveSmoothing

variable (K : Type*) [CommRing K]

abbrev plane : Scheme := Proj (ProjectiveSmoothing.ambientGrading K)
abbrev conic : Scheme := ProjectiveSmoothing.totalScheme K

def quotientGraded : ProjectiveSmoothing.ambientGrading K →+*ᵍ ProjectiveSmoothing.grading K where
  __ := Ideal.Quotient.mk (ProjectiveSmoothing.equationIdeal K)
  map_mem {_i} {a} ha := ⟨a, ha, rfl⟩

theorem quotientGraded_surjective : Function.Surjective (quotientGraded K) :=
  Ideal.Quotient.mk_surjective

theorem quotientGraded_relevant : HomogeneousIdeal.irrelevant (ProjectiveSmoothing.grading K) ≤
    (HomogeneousIdeal.irrelevant (ProjectiveSmoothing.ambientGrading K)).map (quotientGraded K) :=
  SurjectiveGradedProj.relevant _ (quotientGraded_surjective K)

def embedding : conic K ⟶ plane K := Proj.map (quotientGraded K) (quotientGraded_relevant K)

theorem embedding_isClosedImmersion : IsClosedImmersion (embedding K) :=
  SurjectiveGradedProj.map_isClosedImmersion _ (quotientGraded_surjective K)

theorem embedding_range : Set.range (embedding K) =
    ProjectiveSpectrum.zeroLocus (ProjectiveSmoothing.ambientGrading K)
      (ProjectiveSmoothing.equationIdeal K) := by
  change Set.range (ProjectiveSpectrum.comap (quotientGraded K) (quotientGraded_relevant K)) = _
  rw [SurjectiveGradedProj.range_comap _ (quotientGraded_surjective K)]
  congr 1
  ext a
  exact Ideal.Quotient.eq_zero_iff_mem

def planeToSpecBase : plane K ⟶ Spec (CommRingCat.of (ProjectiveSmoothing.Base K)) :=
  Proj.toSpecZero (ProjectiveSmoothing.ambientGrading K) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap (ProjectiveSmoothing.Base K) (ProjectiveSmoothing.ambientGrading K 0)))

def planeChart (i : Fin 3) : (plane K).Opens :=
  Proj.basicOpen (ProjectiveSmoothing.ambientGrading K) (MvPolynomial.X i)

@[simp] theorem embedding_preimage_chart (i : Fin 3) :
    embedding K ⁻¹ᵁ planeChart K i = ProjectiveSmoothing.standardChart K i := rfl

abbrev planeAway (i : Fin 3) :=
  Away (ProjectiveSmoothing.ambientGrading K) (MvPolynomial.X i)
abbrev conicAway (i : Fin 3) :=
  Away (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)

def chartProjection (i : Fin 3) : planeAway K i →+* conicAway K i :=
  Away.map (quotientGraded K) (MvPolynomial.X i)

@[reassoc] theorem chart_square (i : Fin 3) :
    Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
        (ProjectiveSmoothing.variableClass_degree_one K i) Nat.zero_lt_one ≫ embedding K =
      Spec.map (CommRingCat.ofHom (chartProjection K i)) ≫
        Proj.awayι (ProjectiveSmoothing.ambientGrading K) (MvPolynomial.X i)
          (isHomogeneous_X (ProjectiveSmoothing.Base K) i) Nat.zero_lt_one :=
  Proj.awayι_comp_map (quotientGraded K) (quotientGraded_relevant K) Nat.zero_lt_one
    (MvPolynomial.X i) (isHomogeneous_X (ProjectiveSmoothing.Base K) i)

def planeChartGround (i : Fin 3) : ProjectiveSmoothing.Base K →+* planeAway K i :=
  (fromZeroRingHom (ProjectiveSmoothing.ambientGrading K) _).comp
    (algebraMap (ProjectiveSmoothing.Base K) (ProjectiveSmoothing.ambientGrading K 0))

def conicChartGround (i : Fin 3) : ProjectiveSmoothing.Base K →+* conicAway K i :=
  (fromZeroRingHom (ProjectiveSmoothing.grading K) _).comp
    (algebraMap (ProjectiveSmoothing.Base K) (ProjectiveSmoothing.grading K 0))

theorem chartProjection_ground (i : Fin 3) (b : ProjectiveSmoothing.Base K) :
    chartProjection K i (planeChartGround K i b) = conicChartGround K i b := by
  apply HomogeneousLocalization.val_injective
  simp only [chartProjection, planeChartGround, conicChartGround, RingHom.comp_apply,
    fromZeroRingHom, Away.map]
  rfl

@[reassoc] theorem planeChart_base (i : Fin 3) :
    Proj.awayι (ProjectiveSmoothing.ambientGrading K) (MvPolynomial.X i)
        (isHomogeneous_X (ProjectiveSmoothing.Base K) i) Nat.zero_lt_one ≫ planeToSpecBase K =
      Spec.map (CommRingCat.ofHom (planeChartGround K i)) := by
  rw [planeToSpecBase, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

@[reassoc] theorem conicChart_base (i : Fin 3) :
    Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
        (ProjectiveSmoothing.variableClass_degree_one K i) Nat.zero_lt_one ≫
        ProjectiveSmoothing.structureMorphism K =
      Spec.map (CommRingCat.ofHom (conicChartGround K i)) := by
  rw [ProjectiveSmoothing.structureMorphism, ← Category.assoc,
    Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

@[reassoc] theorem embedding_base :
    embedding K ≫ planeToSpecBase K = ProjectiveSmoothing.structureMorphism K := by
  apply (Scheme.openCoverOfIsOpenCover (conic K) (fun i => ProjectiveSmoothing.standardChart K i)
    (ProjectiveSmoothing.standardCharts_cover K)).hom_ext
  intro i
  change (ProjectiveSmoothing.standardChart K i).ι ≫ _ = _
  apply (cancel_epi ((Proj.basicOpenIsoSpec (ProjectiveSmoothing.grading K)
    (ProjectiveSmoothing.variableClass K i) (ProjectiveSmoothing.variableClass_degree_one K i)
      Nat.zero_lt_one).inv)).mp
  change Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
      (ProjectiveSmoothing.variableClass_degree_one K i) Nat.zero_lt_one ≫
      (embedding K ≫ planeToSpecBase K) =
    Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
      (ProjectiveSmoothing.variableClass_degree_one K i) Nat.zero_lt_one ≫
      ProjectiveSmoothing.structureMorphism K
  rw [← Category.assoc, chart_square, Category.assoc, planeChart_base,
    ← Spec.map_comp, conicChart_base]
  congr 1

theorem planeCharts_cover : (⨆ i : Fin 3, planeChart K i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  change a.IsHomogeneous n at ha
  classical
  rw [← Set.image_univ]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hd : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact ha (MvPolynomial.mem_support_iff.mp hm)
  by_contra h
  push Not at h
  have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  simp only [hm0, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hd
  omega

end WP.Geometry.ProjectiveConicO1
