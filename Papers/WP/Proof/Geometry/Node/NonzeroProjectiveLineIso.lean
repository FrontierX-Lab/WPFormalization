import Papers.WP.Proof.Geometry.Node.NonzeroLaurentTransition
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSpecialPoints
import Mathlib.AlgebraicGeometry.Gluing

/-! The fixed projective line charts and their actual Laurent overlap. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.NonzeroProjectiveLine
open Polynomial AlgebraicGeometry HomogeneousLocalization CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
  WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing
  WP.Geometry.ProjectiveScalarFibre WP.Geometry.NonzeroProjectiveLine
variable (K : Type*) [Field K]

def lineEvaluationLaurent : LineAmbient K →ₐ[K] LaurentPolynomial K :=
  MvPolynomial.aeval ![LaurentPolynomial.T (-1), 1]

@[simp] theorem lineEvaluationLaurent_zero : lineEvaluationLaurent K (MvPolynomial.X 0) =
    LaurentPolynomial.T (-1) := by simp [lineEvaluationLaurent]
@[simp] theorem lineEvaluationLaurent_one : lineEvaluationLaurent K (MvPolynomial.X 1) = 1 := by
  simp [lineEvaluationLaurent]

def lineEvaluateAway (f : LineAmbient K) (s : LaurentPolynomial K)
    (hs : lineEvaluationLaurent K f * s = 1) : Away (lineGrading K) f →+* LaurentPolynomial K :=
  (Localization.awayLift (lineEvaluationLaurent K).toRingHom f
    (isUnit_iff_exists_inv.mpr ⟨s, hs⟩)).comp
      (algebraMap _ (Localization.Away f))

theorem lineEvaluateAway_mk (f : LineAmbient K) (s : LaurentPolynomial K)
    (hs : lineEvaluationLaurent K f * s = 1) {d : ℕ} (hd : f ∈ lineGrading K d)
    (n : ℕ) (p : LineAmbient K) (hp : p ∈ lineGrading K (n • d)) :
    lineEvaluateAway K f s hs (Away.mk (lineGrading K) hd n p hp) =
      lineEvaluationLaurent K p * s ^ n :=
  Localization.awayLift_mk (lineEvaluationLaurent K).toRingHom f p s hs n

def linePrimaryEvaluation : LineChart K →+* LaurentPolynomial K :=
  lineEvaluateAway K (MvPolynomial.X 1) 1 (by simp [lineEvaluationLaurent])
def lineInfinityEvaluation : ProjectiveLineInfinity.Chart K →+* LaurentPolynomial K :=
  lineEvaluateAway K (MvPolynomial.X 0) (LaurentPolynomial.T 1) (by
    simp only [lineEvaluationLaurent, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 from rfl,
      LaurentPolynomial.T_zero])

def lineLaurentPolynomial (b : Bool) : Polynomial K →+* LaurentPolynomial K :=
  (Polynomial.aeval (if b then LaurentPolynomial.T 1 else LaurentPolynomial.T (-1)) :
    Polynomial K →ₐ[K] LaurentPolynomial K).toRingHom

theorem linePrimaryEvaluation_eq : linePrimaryEvaluation K =
    (lineLaurentPolynomial K false).comp (lineChartEquiv K).toRingHom := by
  have he : (lineEvaluationLaurent K).toRingHom =
      (lineLaurentPolynomial K false).comp (lineEvaluation K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [lineEvaluationLaurent, lineLaurentPolynomial, lineEvaluation]
    · intro i
      fin_cases i <;> simp [lineEvaluationLaurent, lineEvaluation, lineLaurentPolynomial]
  apply RingHom.ext
  intro a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (lineGrading K) (lineZDegree K) a
  rw [linePrimaryEvaluation, lineEvaluateAway_mk, one_pow, mul_one]
  change lineEvaluationLaurent K p = lineLaurentPolynomial K false (lineChartEvaluation K _)
  rw [lineChartEvaluation_mk]
  exact RingHom.congr_fun he p

theorem lineInfinityEvaluation_eq : lineInfinityEvaluation K =
    (lineLaurentPolynomial K true).comp (ProjectiveLineInfinity.polynomialEquiv K).toRingHom := by
  apply (RingHom.cancel_right (f := (ProjectiveLineInfinity.polynomialEquiv K).symm.toRingHom)
    (ProjectiveLineInfinity.polynomialEquiv K).symm.surjective).mp
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    have ha : (ProjectiveLineInfinity.polynomialEquiv K).symm (C a) =
        Away.mk (lineGrading K) (ProjectiveLineInfinity.degree K) 0 (MvPolynomial.C a)
          (by exact MvPolynomial.isHomogeneous_C (Fin 2) a) := by
      apply (ProjectiveLineInfinity.polynomialEquiv K).injective
      rw [RingEquiv.apply_symm_apply, ProjectiveLineInfinity.polynomialEquiv_ground]
    change lineInfinityEvaluation K ((ProjectiveLineInfinity.polynomialEquiv K).symm (C a)) = _
    rw [ha, lineInfinityEvaluation, lineEvaluateAway_mk]
    simp only [pow_zero, mul_one, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact (lineEvaluationLaurent K).commutes a |>.trans
      ((Polynomial.aeval (LaurentPolynomial.T 1) : Polynomial K →ₐ[K]
        LaurentPolynomial K).commutes a).symm
  · have hx : (ProjectiveLineInfinity.polynomialEquiv K).symm X =
        ProjectiveLineInfinity.coordinate K := by
      apply (ProjectiveLineInfinity.polynomialEquiv K).injective
      rw [RingEquiv.apply_symm_apply, ProjectiveLineInfinity.polynomialEquiv_coordinate]
    change lineInfinityEvaluation K ((ProjectiveLineInfinity.polynomialEquiv K).symm X) = _
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hx, lineInfinityEvaluation, ProjectiveLineInfinity.coordinate, lineEvaluateAway_mk]
    rw [lineEvaluationLaurent_one]
    change (1 : LaurentPolynomial K) * LaurentPolynomial.T 1 ^ 1 =
      lineLaurentPolynomial K true
        (ProjectiveLineInfinity.polynomialEquiv K (ProjectiveLineInfinity.coordinate K))
    rw [ProjectiveLineInfinity.polynomialEquiv_coordinate, one_mul, pow_one]
    exact (Polynomial.aeval_X _).symm

def lineOverlapEvaluation : Away (lineGrading K)
    (MvPolynomial.X 0 * MvPolynomial.X 1) →+* LaurentPolynomial K :=
  lineEvaluateAway K _ (LaurentPolynomial.T 1) (by
    simp only [map_mul, lineEvaluationLaurent, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 from rfl,
      LaurentPolynomial.T_zero])

theorem lineOverlap_primary : (lineOverlapEvaluation K).comp
    (awayMap (lineGrading K) (ProjectiveLineInfinity.degree K)
      (mul_comm (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1))) = linePrimaryEvaluation K := by
  apply RingHom.ext
  intro a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (lineGrading K) (lineZDegree K) a
  rw [RingHom.comp_apply, awayMap_mk]
  change lineEvaluateAway K _ _ _ _ = lineEvaluateAway K _ _ _ _
  rw [lineEvaluateAway_mk, lineEvaluateAway_mk, map_mul, map_pow]
  rw [lineEvaluationLaurent_zero]
  rw [mul_assoc, ← mul_pow, ← LaurentPolynomial.T_add,
    show (-1 : ℤ) + 1 = 0 from rfl, LaurentPolynomial.T_zero]

theorem lineOverlap_infinity : (lineOverlapEvaluation K).comp
    (awayMap (lineGrading K) (lineZDegree K) rfl) = lineInfinityEvaluation K := by
  apply RingHom.ext
  intro a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (lineGrading K)
    (ProjectiveLineInfinity.degree K) a
  rw [RingHom.comp_apply, awayMap_mk]
  change lineEvaluateAway K _ _ _ _ = lineEvaluateAway K _ _ _ _
  rw [lineEvaluateAway_mk, lineEvaluateAway_mk, map_mul, map_pow]
  rw [lineEvaluationLaurent_one]
  rw [one_pow, mul_one]

def linePolynomialChart (b : Bool) : Spec (CommRingCat.of (Polynomial K)) ⟶ projectiveLine K :=
  if b then ProjectiveLineInfinity.embedding K else lineChartEmbedding K

scoped instance linePolynomialChart_open (b : Bool) : IsOpenImmersion (linePolynomialChart K b) := by
  cases b
  · exact lineChartEmbedding_isOpenImmersion K
  · change IsOpenImmersion (ProjectiveLineInfinity.embedding K)
    dsimp only [ProjectiveLineInfinity.embedding]
    infer_instance
open scoped WP.Geometry.NonzeroProjectiveLine

theorem lineLaurent_square :
    Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K false)) ≫ linePolynomialChart K false =
    Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true)) ≫ linePolynomialChart K true := by
  change Spec.map _ ≫ (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
      Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one) =
    Spec.map _ ≫ (Spec.map (CommRingCat.ofHom (ProjectiveLineInfinity.polynomialEquiv K).toRingHom) ≫
      Proj.awayι (lineGrading K) (MvPolynomial.X 0) (ProjectiveLineInfinity.degree K) Nat.zero_lt_one)
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((lineLaurentPolynomial K false).comp
    (lineChartEquiv K).toRingHom)) ≫ _ = Spec.map (CommRingCat.ofHom
      ((lineLaurentPolynomial K true).comp (ProjectiveLineInfinity.polynomialEquiv K).toRingHom)) ≫ _
  rw [← linePrimaryEvaluation_eq, ← lineOverlap_primary,
    ← lineInfinityEvaluation_eq, ← lineOverlap_infinity,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι]


theorem lineLaurent_positive : lineLaurentPolynomial K true =
    algebraMap (Polynomial K) (LaurentPolynomial K) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change Polynomial.aeval (LaurentPolynomial.T 1) (C a) = Polynomial.toLaurent (C a)
    simp only [Polynomial.aeval_C, Polynomial.toLaurent_C]
    rfl
  · change Polynomial.aeval (LaurentPolynomial.T 1) X = Polynomial.toLaurent X
    rw [Polynomial.aeval_X, Polynomial.toLaurent_X]

theorem lineLaurent_negative : lineLaurentPolynomial K false =
    LaurentPolynomial.invert.toRingHom.comp (lineLaurentPolynomial K true) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change Polynomial.aeval (LaurentPolynomial.T (-1)) (C a) =
      LaurentPolynomial.invert (Polynomial.aeval (LaurentPolynomial.T 1) (C a))
    simp only [Polynomial.aeval_C]
    exact (LaurentPolynomial.invert.commutes a).symm
  · change Polynomial.aeval (LaurentPolynomial.T (-1)) X =
      LaurentPolynomial.invert (Polynomial.aeval (LaurentPolynomial.T 1) X)
    rw [Polynomial.aeval_X, Polynomial.aeval_X, LaurentPolynomial.invert_T]

private theorem lineLaurent_positive_open_range :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true))) ∧
      Set.range (Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true))) =
        (PrimeSpectrum.basicOpen (X : Polynomial K) : Set (PrimeSpectrum (Polynomial K))) := by
  let e := IsLocalization.algEquiv (Submonoid.powers (X : Polynomial K))
    (Localization.Away (X : Polynomial K)) (LaurentPolynomial K)
  have h : Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true)) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away (X : Polynomial K)))) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (RingHom.congr_fun (lineLaurent_positive K) a).trans (e.commutes a).symm
  have : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
    change IsIso (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom
    infer_instance
  constructor
  · rw [h]
    infer_instance
  · rw [h]
    change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K)
        (Localization.Away (X : Polynomial K))))).opensRange.1 = _
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact congrArg TopologicalSpace.Opens.carrier
      (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (Polynomial K)) X)

scoped instance lineLaurentPolynomial_open (b : Bool) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K b))) := by
  cases b
  · rw [lineLaurent_negative, CommRingCat.ofHom_comp, Spec.map_comp]
    have : IsIso (Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom)) := by
      change IsIso (Scheme.Spec.mapIso (LaurentPolynomial.invert (R := K)).toRingEquiv.toCommRingCatIso.op).hom
      infer_instance
    have := (lineLaurent_positive_open_range K).1
    infer_instance
  · exact (lineLaurent_positive_open_range K).1
open scoped WP.Geometry.NonzeroProjectiveLine

theorem lineLaurentPolynomial_range (b : Bool) :
    (Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K b))).opensRange =
      PrimeSpectrum.basicOpen (X : Polynomial K) := by
  cases b
  · have h : Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K false)) =
        Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true)) := by
      rw [lineLaurent_negative, CommRingCat.ofHom_comp, Spec.map_comp]
    have : IsIso (Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom)) := by
      change IsIso (Scheme.Spec.mapIso (LaurentPolynomial.invert (R := K)).toRingEquiv.toCommRingCatIso.op).hom
      infer_instance
    simpa only [h, Scheme.Hom.opensRange_comp_of_isIso] using
      (TopologicalSpace.Opens.ext (lineLaurent_positive_open_range K).2)
  · exact TopologicalSpace.Opens.ext (lineLaurent_positive_open_range K).2

theorem linePolynomialChart_infinity_range : (linePolynomialChart K true).opensRange =
    ProjectiveLineSpecialPoints.infinityOpen K := by
  change ((ProjectiveLineInfinity.chartIso K).inv ≫
    (Proj.basicOpen (lineGrading K) (MvPolynomial.X 0)).ι).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  rfl

theorem lineLaurent_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true)))
      (Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K false)))
        (linePolynomialChart K true) (linePolynomialChart K false) := by
  apply IsOpenImmersion.isPullback
  · exact lineLaurent_square K
  · rw [linePolynomialChart_infinity_range, lineLaurentPolynomial_range]
    exact ProjectiveLineSpecialPoints.lineChart_preimage_infinityOpen K

def lineTwoChartCover : (projectiveLine K).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ => Spec (CommRingCat.of (Polynomial K)))
    (linePolynomialChart K) (by
      intro x
      rcases ProjectiveBranchCover.line_affineChart_cover K x with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨false, y, hy⟩
      · exact ⟨true, y, by
          change ProjectiveLineInfinity.embedding K y = x
          rw [ProjectiveLineInfinity.embedding_eq_alternate]
          exact hy⟩) (by intro b; infer_instance)

/-- A two-chart gluing lemma using an actually proved categorical overlap. -/
theorem bool_overlap_compatible {S₀ S₁ X Z P : Scheme}
    (i₀ : S₀ ⟶ X) (i₁ : S₁ ⟶ X) [Mono i₀] [Mono i₁]
    (f₀ : S₀ ⟶ Z) (f₁ : S₁ ⟶ Z) (a : P ⟶ S₀) (b : P ⟶ S₁)
    (hpb : IsPullback a b i₀ i₁) (h : a ≫ f₀ = b ≫ f₁) :
    pullback.fst i₀ i₁ ≫ f₀ = pullback.snd i₀ i₁ ≫ f₁ := by
  apply (cancel_epi hpb.isoPullback.hom).mp
  simpa only [← Category.assoc, hpb.isoPullback_hom_fst, hpb.isoPullback_hom_snd] using h

variable (c : K) (hc : c ≠ 0)

def parameterScale : Polynomial K ≃ₐ[K] Polynomial K :=
  Polynomial.algEquivOfCompEqX (C c * X) (C c⁻¹ * X)
    (by simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        rw [← mul_assoc, ← Polynomial.C_mul]; simp only [mul_inv_cancel₀ hc, map_one, one_mul])
    (by simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        rw [← mul_assoc, ← Polynomial.C_mul]; simp only [inv_mul_cancel₀ hc, map_one, one_mul])

@[simp] theorem parameterScale_X : parameterScale K c hc X = C c * X := Polynomial.aeval_X _
@[simp] theorem parameterScale_symm_X : (parameterScale K c hc).symm X = C c⁻¹ * X :=
  Polynomial.aeval_X _

def parameterScaleIso : Spec (CommRingCat.of (Polynomial K)) ≅
    Spec (CommRingCat.of (Polynomial K)) :=
  Scheme.Spec.mapIso (parameterScale K c hc).toRingEquiv.toCommRingCatIso.op

/-- The Y chart is rescaled by w=cv, with no change of the base scalar c. -/
def fibreLocalToLine (b : Bool) : Spec (CommRingCat.of (Polynomial K)) ⟶ projectiveLine K :=
  if b then (parameterScaleIso K c hc).hom ≫ linePolynomialChart K true
  else linePolynomialChart K false

def lineLocalToFibre (b : Bool) : Spec (CommRingCat.of (Polynomial K)) ⟶
    ProjectiveScalarFibre.Fibre K c :=
  if b then (parameterScaleIso K c hc).inv ≫ polynomialChart K c true
  else polynomialChart K c false

theorem laurent_scale_to_line : laurentToPolynomial K c hc true ≫ (parameterScaleIso K c hc).hom =
    Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true)) := by
  rw [laurentToPolynomial_eq]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (parameterScale K c hc).toRingHom) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change Polynomial.aeval (overlapValue K c true) (parameterScale K c hc (C a)) = _
    have hC : parameterScale K c hc (C a) = C a := (parameterScale K c hc).commutes a
    rw [hC]
    exact (Polynomial.aeval (overlapValue K c true) : Polynomial K →ₐ[K]
      LaurentPolynomial K).commutes a |>.trans
        ((Polynomial.aeval (LaurentPolynomial.T 1) : Polynomial K →ₐ[K]
          LaurentPolynomial K).commutes a).symm
  · change Polynomial.aeval (overlapValue K c true) (parameterScale K c hc X) = _
    rw [parameterScale_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change LaurentPolynomial.C c * (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T 1) =
      Polynomial.aeval (LaurentPolynomial.T 1) X
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, Polynomial.aeval_X]

theorem line_laurent_scale_to_fibre : Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true)) ≫
    (parameterScaleIso K c hc).inv = laurentToPolynomial K c hc true := by
  rw [← laurent_scale_to_line K c hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem fibreLocals_compatible : ∀ b₀ b₁ : Bool,
    pullback.fst (polynomialChart K c b₀) (polynomialChart K c b₁) ≫ fibreLocalToLine K c hc b₀ =
      pullback.snd _ _ ≫ fibreLocalToLine K c hc b₁ := by
  have h : laurentToPolynomial K c hc false ≫ fibreLocalToLine K c hc false =
      laurentToPolynomial K c hc true ≫ fibreLocalToLine K c hc true := by
    change laurentToPolynomial K c hc false ≫ linePolynomialChart K false =
      laurentToPolynomial K c hc true ≫ (parameterScaleIso K c hc).hom ≫ linePolynomialChart K true
    rw [← Category.assoc, laurent_scale_to_line, laurentToPolynomial_eq]
    exact lineLaurent_square K
  intro b₀ b₁
  cases b₀ <;> cases b₁
  · have he : pullback.fst (polynomialChart K c false) (polynomialChart K c false) =
        pullback.snd _ _ := (cancel_mono _).mp pullback.condition
    rw [he]
  · exact bool_overlap_compatible _ _ _ _ _ _ (laurentOverlap_isPullback K c hc).flip h
  · exact bool_overlap_compatible _ _ _ _ _ _ (laurentOverlap_isPullback K c hc) h.symm
  · have he : pullback.fst (polynomialChart K c true) (polynomialChart K c true) =
        pullback.snd _ _ := (cancel_mono _).mp pullback.condition
    rw [he]

def fibreToLine : ProjectiveScalarFibre.Fibre K c ⟶ projectiveLine K :=
  (twoChartCover K c hc).glueMorphisms (fibreLocalToLine K c hc) (fibreLocals_compatible K c hc)

@[reassoc] theorem polynomialChart_fibreToLine (b : Bool) :
    polynomialChart K c b ≫ fibreToLine K c hc = fibreLocalToLine K c hc b :=
  (twoChartCover K c hc).ι_glueMorphisms _ _ b

theorem lineLocals_compatible : ∀ b₀ b₁ : Bool,
    pullback.fst (linePolynomialChart K b₀) (linePolynomialChart K b₁) ≫ lineLocalToFibre K c hc b₀ =
      pullback.snd _ _ ≫ lineLocalToFibre K c hc b₁ := by
  have h : Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K false)) ≫
      lineLocalToFibre K c hc false =
    Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K true)) ≫ lineLocalToFibre K c hc true := by
    change Spec.map _ ≫ polynomialChart K c false =
      Spec.map _ ≫ (parameterScaleIso K c hc).inv ≫ polynomialChart K c true
    rw [← Category.assoc, line_laurent_scale_to_fibre]
    change Spec.map (CommRingCat.ofHom (Polynomial.aeval (overlapValue K c false) :
      Polynomial K →ₐ[K] LaurentPolynomial K).toRingHom) ≫ polynomialChart K c false = _
    rw [← laurentToPolynomial_eq K c hc false, laurentToPolynomial_chart,
      laurentToPolynomial_chart]
  intro b₀ b₁
  cases b₀ <;> cases b₁
  · have he : pullback.fst (linePolynomialChart K false) (linePolynomialChart K false) =
        pullback.snd _ _ := (cancel_mono _).mp pullback.condition
    rw [he]
  · exact bool_overlap_compatible _ _ _ _ _ _ (lineLaurent_isPullback K).flip h
  · exact bool_overlap_compatible _ _ _ _ _ _ (lineLaurent_isPullback K) h.symm
  · have he : pullback.fst (linePolynomialChart K true) (linePolynomialChart K true) =
        pullback.snd _ _ := (cancel_mono _).mp pullback.condition
    rw [he]

def lineToFibre : projectiveLine K ⟶ ProjectiveScalarFibre.Fibre K c :=
  (lineTwoChartCover K).glueMorphisms (lineLocalToFibre K c hc) (lineLocals_compatible K c hc)

@[reassoc] theorem linePolynomialChart_lineToFibre (b : Bool) :
    linePolynomialChart K b ≫ lineToFibre K c hc = lineLocalToFibre K c hc b :=
  (lineTwoChartCover K).ι_glueMorphisms _ _ b

theorem fibreToLine_lineToFibre : fibreToLine K c hc ≫ lineToFibre K c hc = 𝟙 _ := by
  apply (twoChartCover K c hc).hom_ext
  intro b
  change Bool at b
  change polynomialChart K c b ≫ _ = polynomialChart K c b ≫ _
  rw [← Category.assoc, polynomialChart_fibreToLine]
  cases b
  · change linePolynomialChart K false ≫ _ = _
    rw [linePolynomialChart_lineToFibre, Category.comp_id]
    rfl
  · change ((parameterScaleIso K c hc).hom ≫ linePolynomialChart K true) ≫ _ = _
    rw [Category.assoc, linePolynomialChart_lineToFibre]
    change (parameterScaleIso K c hc).hom ≫
      (parameterScaleIso K c hc).inv ≫ polynomialChart K c true = _
    rw [Iso.hom_inv_id_assoc, Category.comp_id]

theorem lineToFibre_fibreToLine : lineToFibre K c hc ≫ fibreToLine K c hc = 𝟙 _ := by
  apply (lineTwoChartCover K).hom_ext
  intro b
  change Bool at b
  change linePolynomialChart K b ≫ _ = linePolynomialChart K b ≫ _
  rw [← Category.assoc, linePolynomialChart_lineToFibre]
  cases b
  · change polynomialChart K c false ≫ _ = _
    rw [polynomialChart_fibreToLine, Category.comp_id]
    rfl
  · change ((parameterScaleIso K c hc).inv ≫ polynomialChart K c true) ≫ _ = _
    rw [Category.assoc, polynomialChart_fibreToLine]
    change (parameterScaleIso K c hc).inv ≫
      (parameterScaleIso K c hc).hom ≫ linePolynomialChart K true = _
    rw [Iso.inv_hom_id_assoc, Category.comp_id]

/-- The unchanged literal categorical c-fibre is the original Proj K[Fin 2]. -/
def fibreIso : ProjectiveScalarFibre.Fibre K c ≅ projectiveLine K :=
  ⟨fibreToLine K c hc, lineToFibre K c hc,
    fibreToLine_lineToFibre K c hc, lineToFibre_fibreToLine K c hc⟩


/-- The ordinary coefficient-K structure map of the fixed Proj K[Fin 2]. -/
def lineStructureMorphism : projectiveLine K ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (lineGrading K) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (lineGrading K 0)))

@[reassoc] theorem linePolynomialChart_ground (b : Bool) : linePolynomialChart K b ≫
    lineStructureMorphism K = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
  cases b
  · change (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
      Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one) ≫
        (Proj.toSpecZero (lineGrading K) ≫ Spec.map _) = _
    rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (lineChartEquiv K).commutes a
  · change (Spec.map (CommRingCat.ofHom (ProjectiveLineInfinity.polynomialEquiv K).toRingHom) ≫
      Proj.awayι (lineGrading K) (MvPolynomial.X 0) (ProjectiveLineInfinity.degree K)
        Nat.zero_lt_one) ≫ (Proj.toSpecZero (lineGrading K) ≫ Spec.map _) = _
    rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact ProjectiveLineInfinity.polynomialEquiv_ground K a

@[reassoc] theorem parameterScaleIso_inv_ground : (parameterScaleIso K c hc).inv ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
  change Spec.map (CommRingCat.ofHom (parameterScale K c hc).symm.toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (parameterScale K c hc).symm.commutes a

@[reassoc] theorem lineToFibre_ground : lineToFibre K c hc ≫
    ProjectiveScalarFibre.structureMorphism K c = lineStructureMorphism K := by
  apply (lineTwoChartCover K).hom_ext
  intro b
  change Bool at b
  change linePolynomialChart K b ≫ _ = linePolynomialChart K b ≫ _
  rw [← Category.assoc, linePolynomialChart_lineToFibre, linePolynomialChart_ground]
  cases b
  · exact polynomialChart_ground K c false
  · change ((parameterScaleIso K c hc).inv ≫ polynomialChart K c true) ≫ _ = _
    rw [Category.assoc, polynomialChart_ground, parameterScaleIso_inv_ground]

@[reassoc] theorem fibreIso_inv_ground : (fibreIso K c hc).inv ≫
    ProjectiveScalarFibre.structureMorphism K c = lineStructureMorphism K := lineToFibre_ground K c hc

@[reassoc] theorem fibreIso_hom_ground : (fibreIso K c hc).hom ≫ lineStructureMorphism K =
    ProjectiveScalarFibre.structureMorphism K c := by
  rw [← fibreIso_inv_ground K c hc, Iso.hom_inv_id_assoc]

/-- The actual projective parameterization of the original total scheme. -/
def parameterization : projectiveLine K ⟶ ProjectiveSmoothing.totalScheme K :=
  lineToFibre K c hc ≫ ProjectiveScalarFibre.toTotal K c

@[reassoc] theorem parameterization_base : parameterization K c hc ≫
    ProjectiveSmoothing.structureMorphism K =
      lineStructureMorphism K ≫ ProjectiveScalarFibre.scalarPoint K c := by
  rw [parameterization, Category.assoc, ProjectiveScalarFibre.base_square,
    ← Category.assoc, lineToFibre_ground]

@[reassoc] theorem parameterization_ground : parameterization K c hc ≫
    ProjectiveSmoothing.groundMorphism K = lineStructureMorphism K := by
  rw [parameterization, Category.assoc, ProjectiveScalarFibre.ground_square, lineToFibre_ground]

@[reassoc] theorem fibreIso_inv_fst : (fibreIso K c hc).inv ≫
    pullback.fst (ProjectiveSmoothing.structureMorphism K) (ProjectiveScalarFibre.scalarPoint K c) =
      parameterization K c hc := rfl

@[reassoc] theorem fibreIso_inv_snd : (fibreIso K c hc).inv ≫
    pullback.snd (ProjectiveSmoothing.structureMorphism K) (ProjectiveScalarFibre.scalarPoint K c) =
      lineStructureMorphism K := fibreIso_inv_ground K c hc

theorem fibreIso_inv_eq_lift : (fibreIso K c hc).inv =
    pullback.lift (parameterization K c hc) (lineStructureMorphism K)
      (parameterization_base K c hc) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    rfl
  · rw [pullback.lift_snd]
    exact fibreIso_inv_snd K c hc

@[reassoc] theorem parameterization_X : linePolynomialChart K false ≫ parameterization K c hc =
    Spec.map (CommRingCat.ofHom (coefficientEvaluation K c)) ≫
      ProjectiveZeroFiber.familyInfinityEmbedding K false := by
  rw [parameterization, ← Category.assoc, linePolynomialChart_lineToFibre]
  exact polynomialChart_total K c false

@[reassoc] theorem parameterization_Y : linePolynomialChart K true ≫ parameterization K c hc =
    (parameterScaleIso K c hc).inv ≫ Spec.map (CommRingCat.ofHom (coefficientEvaluation K c)) ≫
      ProjectiveZeroFiber.familyInfinityEmbedding K true := by
  rw [parameterization, ← Category.assoc, linePolynomialChart_lineToFibre]
  change ((parameterScaleIso K c hc).inv ≫ polynomialChart K c true) ≫ _ = _
  rw [Category.assoc, polynomialChart_total]

def complexFibreIso (c : ℂ) (hc : c ≠ 0) :
    ProjectiveScalarFibre.Fibre ℂ c ≅ projectiveLine ℂ := fibreIso ℂ c hc

@[reassoc] theorem complexFibreIso_inv_ground (c : ℂ) (hc : c ≠ 0) :
    (complexFibreIso c hc).inv ≫ ProjectiveScalarFibre.structureMorphism ℂ c =
      lineStructureMorphism ℂ := fibreIso_inv_ground ℂ c hc

end WP.Geometry.NonzeroProjectiveLine
