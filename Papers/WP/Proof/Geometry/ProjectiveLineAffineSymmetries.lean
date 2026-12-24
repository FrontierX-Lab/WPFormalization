import Papers.WP.Proof.Geometry.ActualSmoothBaseMarkedTrivialization
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped WP.Geometry.RelativeP1 WP.Geometry.UnitConicP1
namespace WP.Geometry.P1AffineSymmetries
open ProjectiveNodeComponents
variable (K : Type) [Field K]

/-- Independent homogeneous linear substitution [U:V] ↦ [V-U:V]. -/
def reflectionPolynomial : LineAmbient K →ₐ[K] LineAmbient K :=
  MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.X 0, MvPolynomial.X 1]

theorem reflectionPolynomial_twice (p : LineAmbient K) :
    reflectionPolynomial K (reflectionPolynomial K p) = p := by
  have h : (reflectionPolynomial K).comp (reflectionPolynomial K) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [reflectionPolynomial]
  exact AlgHom.congr_fun h p

def reflectionGraded : lineGrading K →+*ᵍ lineGrading K where
  __ := (reflectionPolynomial K).toRingHom
  map_mem {_n} {_p} hp := by
    change (MvPolynomial.aeval
      ![MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0, MvPolynomial.X 1] _p).IsHomogeneous _n
    have hg : ∀ i : Fin 2,
        ((![MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0, MvPolynomial.X 1] :
          Fin 2 → LineAmbient K) i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).sub
          (MvPolynomial.isHomogeneous_X K (0 : Fin 2))
      · exact MvPolynomial.isHomogeneous_X K (1 : Fin 2)
    have h := hp.aeval (n := 1)
      ![MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0, MvPolynomial.X 1] hg
    rw [Nat.one_mul] at h
    exact h

theorem reflectionGraded_twice (p : LineAmbient K) :
    reflectionGraded K (reflectionGraded K p) = p := reflectionPolynomial_twice K p

theorem reflection_relevant : HomogeneousIdeal.irrelevant (lineGrading K) ≤
    (HomogeneousIdeal.irrelevant (lineGrading K)).map (reflectionGraded K) :=
  SplitGradedProj.relevant _ _ (reflectionGraded_twice K)

def reflection : projectiveLine K ⟶ projectiveLine K :=
  Proj.map (reflectionGraded K) (reflection_relevant K)

theorem reflection_twice : reflection K ≫ reflection K = 𝟙 _ := by
  have h : (reflectionGraded K).comp (reflectionGraded K) = GradedRingHom.id (lineGrading K) := by
    apply GradedRingHom.ext
    exact reflectionPolynomial_twice K
  rw [reflection, ← Proj.map_comp]
  simpa only [h] using (Proj.map_id (𝒜 := lineGrading K))

def reflectionIso : projectiveLine K ≅ projectiveLine K :=
  ⟨reflection K, reflection K, reflection_twice K, reflection_twice K⟩

def polynomialReflection (R : Type) [CommRing R] : Polynomial R →ₐ[R] Polynomial R :=
  Polynomial.aeval (1 - X)

@[simp] theorem reflection_X_one : reflectionGraded K (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [reflectionGraded, reflectionPolynomial]

def reflectionChart : LineChart K →+* LineChart K :=
  HomogeneousLocalization.map (reflectionGraded K) (by
    rintro a ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [map_pow, reflection_X_one])

theorem reflectionChart_mk (n : ℕ) (p : LineAmbient K)
    (hp : p ∈ lineGrading K (n • (1 : ℕ))) :
    reflectionChart K (Away.mk (lineGrading K) (lineZDegree K) n p hp) =
      Away.mk (lineGrading K) (lineZDegree K) n (reflectionGraded K p)
        ((reflectionGraded K).map_mem hp) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (reflectionGraded K p)
    ⟨reflectionGraded K (MvPolynomial.X 1 ^ n), _⟩ = _
  simp only [map_pow, reflection_X_one, Away.val_mk]

theorem evaluation_reflection : (lineEvaluation K).comp (reflectionPolynomial K) =
    (polynomialReflection K).comp (lineEvaluation K) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [lineEvaluation, reflectionPolynomial, polynomialReflection]

theorem reflectionChart_evaluation : (lineChartEquiv K).toRingHom.comp (reflectionChart K) =
    (polynomialReflection K).toRingHom.comp (lineChartEquiv K).toRingHom := by
  apply RingHom.ext
  intro a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (lineGrading K) (lineZDegree K) a
  change lineChartEvaluation K (reflectionChart K (Away.mk _ _ n p hp)) =
    polynomialReflection K (lineChartEvaluation K (Away.mk _ _ n p hp))
  rw [reflectionChart_mk, lineChartEvaluation_mk, lineChartEvaluation_mk]
  exact AlgHom.congr_fun (evaluation_reflection K) p

/-- The ENTIRE original affine chart, not merely its K-rational points. -/
@[reassoc] theorem primary_reflection : lineChartEmbedding K ≫ reflection K =
    Spec.map (CommRingCat.ofHom (polynomialReflection K).toRingHom) ≫ lineChartEmbedding K := by
  have h : Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one ≫
      reflection K = Spec.map (CommRingCat.ofHom (reflectionChart K)) ≫
        Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one := by
    have h := Proj.awayι_comp_map (reflectionGraded K) (reflection_relevant K)
      Nat.zero_lt_one (MvPolynomial.X (1 : Fin 2)) (lineZDegree K)
    have natural (t : LineAmbient K) (ht : reflectionGraded K (MvPolynomial.X 1) = t) :
        Proj.awayι (lineGrading K) t (ht ▸ (reflectionGraded K).map_mem (lineZDegree K))
          Nat.zero_lt_one ≫ reflection K =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (reflectionGraded K)
          (P := Submonoid.powers (MvPolynomial.X (1 : Fin 2)))
          (Q := Submonoid.powers t) (by
            rintro a ⟨n, rfl⟩
            refine ⟨n, ?_⟩
            rw [map_pow, ht]))) ≫
          Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one := by
      subst t
      exact h
    exact natural _ (reflection_X_one K)
  change (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
    Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one) ≫
      reflection K = Spec.map (CommRingCat.ofHom (polynomialReflection K).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
          Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one)
  rw [Category.assoc, h, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((lineChartEquiv K).toRingHom.comp (reflectionChart K))) ≫ _ = _
  rw [reflectionChart_evaluation, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

@[reassoc] theorem reflection_ground : reflection K ≫
    NonzeroProjectiveLine.lineStructureMorphism K =
      NonzeroProjectiveLine.lineStructureMorphism K := by
  let : IsReduced (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_reduced K
  let : IsDominant (lineChartEmbedding K) := ProjectiveLineRigidity.primary_dominant K
  apply ext_of_isDominant_of_isSeparated (terminal.from (Spec (CommRingCat.of K)))
    (Subsingleton.elim _ _) (lineChartEmbedding K)
  rw [← Category.assoc, primary_reflection, Category.assoc]
  change Spec.map (CommRingCat.ofHom (polynomialReflection K).toRingHom) ≫
    (NonzeroProjectiveLine.linePolynomialChart K false ≫
      NonzeroProjectiveLine.lineStructureMorphism K) =
    NonzeroProjectiveLine.linePolynomialChart K false ≫
      NonzeroProjectiveLine.lineStructureMorphism K
  rw [NonzeroProjectiveLine.linePolynomialChart_ground, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun c => (polynomialReflection K).commutes c)

theorem reflection_preimage_primary : reflection K ⁻¹ᵁ lineZChart K = lineZChart K := by
  change Proj.map (reflectionGraded K) (reflection_relevant K) ⁻¹ᵁ
    Proj.basicOpen (lineGrading K) (MvPolynomial.X 1) = _
  rw [Proj.map_preimage_basicOpen, reflection_X_one]
  rfl

/-- Fixed infinity is a WHOLE K-scheme point, proved through its actual chart residue. -/
@[reassoc] theorem infinity_reflection : ProjectiveLineSpecialPoints.infinityPoint K ≫
    reflection K = ProjectiveLineSpecialPoints.infinityPoint K := by
  have hr : Set.range (ProjectiveLineSpecialPoints.infinityPoint K ≫ reflection K) ⊆
      Set.range (ProjectiveLineInfinity.embedding K) := by
    rintro z ⟨x, rfl⟩
    have hn : (ProjectiveLineSpecialPoints.infinityPoint K ≫ reflection K) x ∉ lineZChart K := by
      change x ∉ ProjectiveLineSpecialPoints.infinityPoint K ⁻¹ᵁ
        (reflection K ⁻¹ᵁ lineZChart K)
      rw [reflection_preimage_primary, ProjectiveLineSpecialPoints.infinityPoint_preimage_z]
      simp
    have hi : (ProjectiveLineSpecialPoints.infinityPoint K ≫ reflection K) x ∈
        ProjectiveLineSpecialPoints.infinityOpen K := by
      rcases ProjectiveBranchCover.line_basicOpen_cover K
        ((ProjectiveLineSpecialPoints.infinityPoint K ≫ reflection K) x) with h | h
      · exact h
      · exact (hn h).elim
    rw [← NonzeroProjectiveLine.linePolynomialChart_infinity_range] at hi
    exact hi
  have : IsOpenImmersion (ProjectiveLineInfinity.embedding K) :=
    NonzeroProjectiveLine.linePolynomialChart_open K true
  let l := IsOpenImmersion.lift (ProjectiveLineInfinity.embedding K)
    (ProjectiveLineSpecialPoints.infinityPoint K ≫ reflection K) hr
  have hl : l ≫ ProjectiveLineInfinity.embedding K =
      ProjectiveLineSpecialPoints.infinityPoint K ≫ reflection K := IsOpenImmersion.lift_fac _ _ _
  have hz : l ⁻¹ᵁ PrimeSpectrum.basicOpen (X : Polynomial K) = ⊥ := by
    rw [← ProjectiveLineSpecialPoints.infinityChart_preimage_z, ← Scheme.Hom.comp_preimage,
      hl, Scheme.Hom.comp_preimage, reflection_preimage_primary,
      ProjectiveLineSpecialPoints.infinityPoint_preimage_z]
  let r : Polynomial K →+* K := (Spec.preimage l).hom
  have hx : r X = 0 := by
    have h := hz
    rw [← Spec.map_preimage l] at h
    erw [SpecMap_preimage_basicOpen] at h
    exact isNilpotent_iff_eq_zero.mp ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp h)
  have hg : l ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = 𝟙 _ := by
    rw [← NonzeroProjectiveLine.linePolynomialChart_ground K true]
    change l ≫ ProjectiveLineInfinity.embedding K ≫
      NonzeroProjectiveLine.lineStructureMorphism K = _
    rw [← Category.assoc, hl, Category.assoc, reflection_ground]
    change Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom) ≫
      (NonzeroProjectiveLine.linePolynomialChart K true ≫
        NonzeroProjectiveLine.lineStructureMorphism K) = _
    rw [NonzeroProjectiveLine.linePolynomialChart_ground, ← Spec.map_comp]
    have he : (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom.comp
        (algebraMap K (Polynomial K)) = RingHom.id K := by
      apply RingHom.ext
      intro c
      exact Polynomial.aeval_C _ c
    change Spec.map (CommRingCat.ofHom
      ((Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom.comp
        (algebraMap K (Polynomial K)))) = _
    rw [he]
    exact Spec.map_id _
  have hC : r.comp C = RingHom.id K := by
    have h := hg
    rw [← Spec.map_preimage l, ← Spec.map_comp, ← Spec.map_id (CommRingCat.of K)] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have he : r = evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change r (C c) = Polynomial.eval 0 (C c)
      rw [Polynomial.eval_C]
      exact RingHom.congr_fun hC c
    · change r X = Polynomial.eval 0 X
      rw [Polynomial.eval_X, hx]
  have he' : l = Spec.map (CommRingCat.ofHom (evalRingHom (0 : K))) := by
    rw [← Spec.map_preimage l]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) he
  rw [he'] at hl
  exact hl.symm

variable (R : Type) [CommRing R] (ρ : Polynomial K →+* R)

def relativeReflectionIso : RelativeP1.Line K R ρ ≅ RelativeP1.Line K R ρ := by
  letI : IsIso (reflection K) := (reflectionIso K).isIso_hom
  exact asIso (pullback.map _ _ _ _ (reflection K) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, reflection_ground]) (by simp only [Category.comp_id,
      Category.id_comp]))

@[reassoc] theorem relativeReflection_original : (relativeReflectionIso K R ρ).hom ≫
    RelativeP1.toLine K R ρ = RelativeP1.toLine K R ρ ≫ reflection K :=
  pullback.lift_fst _ _ _

@[reassoc] theorem relativeReflection_ground : (relativeReflectionIso K R ρ).hom ≫
    RelativeP1.toBase K R ρ = RelativeP1.toBase K R ρ := by
  change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
  rw [pullback.lift_snd, Category.comp_id]
  rfl

/-- A scheme-valued point over the arbitrary base ring, independently on the actual P1 charts. -/
def point (b : Bool) (r : R) : Spec (CommRingCat.of R) ⟶ RelativeP1.Line K R ρ :=
  Spec.map (CommRingCat.ofHom (evalRingHom r)) ≫ RelativeP1.polynomialChart K R ρ b

@[reassoc] theorem point_original (b : Bool) (r : R) : point K R ρ b r ≫ RelativeP1.toLine K R ρ =
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (ρ.comp C) r)) ≫
      NonzeroProjectiveLine.linePolynomialChart K b := by
  rw [point, Category.assoc, RelativeP1.polynomialChart_original, ← Category.assoc,
    ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp [RelativeP1.coefficientMap]
  · simp

@[reassoc] theorem point_ground (b : Bool) (r : R) : point K R ρ b r ≫
    RelativeP1.toBase K R ρ = 𝟙 _ := by
  rw [point, Category.assoc, RelativeP1.polynomialChart_ground, ← Spec.map_comp]
  have h : (evalRingHom r).comp (algebraMap R (Polynomial R)) = RingHom.id R := by
    apply RingHom.ext
    intro c
    exact Polynomial.eval_C
  change Spec.map (CommRingCat.ofHom
    ((evalRingHom r).comp (algebraMap R (Polynomial R)))) = _
  rw [h]
  exact Spec.map_id _

@[reassoc] theorem relativeReflection_point (r : R) : point K R ρ false r ≫
    (relativeReflectionIso K R ρ).hom = point K R ρ false (1 - r) := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ RelativeP1.toLine K R ρ = _ ≫ RelativeP1.toLine K R ρ
    rw [Category.assoc, relativeReflection_original, point_original_assoc, point_original]
    change Spec.map _ ≫ (lineChartEmbedding K ≫ reflection K) = _
    rw [primary_reflection, ← Category.assoc, ← Spec.map_comp]
    congr 1
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change Polynomial.eval₂ (ρ.comp C) r (polynomialReflection K (C c)) = _
      have hc : polynomialReflection K (C c) = C c := (polynomialReflection K).commutes c
      rw [hc]
      simp
    · change Polynomial.eval₂ (ρ.comp C) r (polynomialReflection K X) = _
      rw [polynomialReflection, Polynomial.aeval_X]
      simp
  · change (_ ≫ _) ≫ RelativeP1.toBase K R ρ = _ ≫ RelativeP1.toBase K R ρ
    rw [Category.assoc, relativeReflection_ground, point_ground, point_ground]

@[reassoc] theorem relativeReflection_infinity : point K R ρ true 0 ≫
    (relativeReflectionIso K R ρ).hom = point K R ρ true 0 := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ RelativeP1.toLine K R ρ = _ ≫ RelativeP1.toLine K R ρ
    rw [Category.assoc, relativeReflection_original, point_original_assoc, point_original]
    have he : Polynomial.eval₂RingHom (ρ.comp C) (0 : R) =
        (ρ.comp C).comp (evalRingHom (0 : K)) := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro c
        simp
      · simp
    rw [he, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc]
    change Spec.map (CommRingCat.ofHom (ρ.comp C)) ≫
      (ProjectiveLineSpecialPoints.infinityPoint K ≫ reflection K) =
      Spec.map (CommRingCat.ofHom (ρ.comp C)) ≫ ProjectiveLineSpecialPoints.infinityPoint K
    rw [infinity_reflection]
  · change (_ ≫ _) ≫ RelativeP1.toBase K R ρ = _ ≫ RelativeP1.toBase K R ρ
    rw [Category.assoc, relativeReflection_ground, point_ground]

variable (c : Rˣ)

/-- A common ACTUAL Laurent map for the two polynomial rescalings. -/
def scalingLaurent : LaurentPolynomial R →+* LaurentPolynomial R :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    ((Units.map LaurentPolynomial.C.toMonoidHom c⁻¹) * RelativeP1.variableUnit R)

@[simp] theorem scalingLaurent_C (r : R) : scalingLaurent R c (LaurentPolynomial.C r) =
    LaurentPolynomial.C r := LaurentPolynomial.eval₂_C _ _ _

@[simp] theorem scalingLaurent_T : scalingLaurent R c (LaurentPolynomial.T 1) =
    LaurentPolynomial.C (↑c⁻¹ : R) * LaurentPolynomial.T 1 := by
  rw [scalingLaurent, LaurentPolynomial.eval₂_T]
  simp only [zpow_one]
  rfl

@[simp] theorem scalingLaurent_T_neg : scalingLaurent R c (LaurentPolynomial.T (-1)) =
    LaurentPolynomial.C (c : R) * LaurentPolynomial.T (-1) := by
  rw [scalingLaurent, LaurentPolynomial.eval₂_T]
  simp only [zpow_neg_one]
  change LaurentPolynomial.T (-1) * LaurentPolynomial.C (c : R) = _
  exact mul_comm _ _

def scalingChartIso (b : Bool) : Spec (CommRingCat.of (Polynomial R)) ≅
    Spec (CommRingCat.of (Polynomial R)) :=
  if b then (UnitConicP1.scaleIso R c).symm else UnitConicP1.scaleIso R c

theorem scaling_overlap (b : Bool) : RelativeP1.overlapMorphism R b ≫
    (scalingChartIso R c b).hom = Spec.map (CommRingCat.ofHom (scalingLaurent R c)) ≫
      RelativeP1.overlapMorphism R b := by
  cases b
  · change Spec.map (CommRingCat.ofHom (RelativeP1.overlapRingMap R false)) ≫
      Spec.map (CommRingCat.ofHom (UnitConicP1.scale R c).toRingHom) = _
    rw [RelativeP1.overlapMorphism, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      change RelativeP1.overlapRingMap R false (UnitConicP1.scale R c (C r)) =
        scalingLaurent R c (RelativeP1.overlapRingMap R false (C r))
      have hc : UnitConicP1.scale R c (C r) = C r := (UnitConicP1.scale R c).commutes r
      rw [hc, RelativeP1.overlapRingMap_C, scalingLaurent_C]
    · change RelativeP1.overlapRingMap R false (UnitConicP1.scale R c X) =
        scalingLaurent R c (RelativeP1.overlapRingMap R false X)
      rw [UnitConicP1.scale_X, map_mul, RelativeP1.overlapRingMap_C,
        RelativeP1.overlapRingMap_X]
      simp only [Bool.false_eq_true, ite_false, scalingLaurent_T_neg]
  · change Spec.map (CommRingCat.ofHom (RelativeP1.overlapRingMap R true)) ≫
      Spec.map (CommRingCat.ofHom (UnitConicP1.scale R c).symm.toRingHom) = _
    rw [RelativeP1.overlapMorphism, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      change RelativeP1.overlapRingMap R true ((UnitConicP1.scale R c).symm (C r)) =
        scalingLaurent R c (RelativeP1.overlapRingMap R true (C r))
      have hc : (UnitConicP1.scale R c).symm (C r) = C r :=
        (UnitConicP1.scale R c).symm.commutes r
      rw [hc, RelativeP1.overlapRingMap_C, scalingLaurent_C]
    · change RelativeP1.overlapRingMap R true ((UnitConicP1.scale R c).symm X) =
        scalingLaurent R c (RelativeP1.overlapRingMap R true X)
      rw [UnitConicP1.scale_symm_X, map_mul, RelativeP1.overlapRingMap_C,
        RelativeP1.overlapRingMap_X]
      simp only [ite_true, scalingLaurent_T]

def scalingLocal (b : Bool) : Spec (CommRingCat.of (Polynomial R)) ⟶ RelativeP1.Line K R ρ :=
  (scalingChartIso R c b).hom ≫ RelativeP1.polynomialChart K R ρ b

theorem scalingLocals_compatible : ∀ b₀ b₁ : Bool,
    pullback.fst (RelativeP1.polynomialChart K R ρ b₀) (RelativeP1.polynomialChart K R ρ b₁) ≫
      scalingLocal K R ρ c b₀ = pullback.snd _ _ ≫ scalingLocal K R ρ c b₁ := by
  have h : RelativeP1.overlapMorphism R false ≫ scalingLocal K R ρ c false =
      RelativeP1.overlapMorphism R true ≫ scalingLocal K R ρ c true := by
    change RelativeP1.overlapMorphism R false ≫ (scalingChartIso R c false).hom ≫
        RelativeP1.polynomialChart K R ρ false =
      RelativeP1.overlapMorphism R true ≫ (scalingChartIso R c true).hom ≫
        RelativeP1.polynomialChart K R ρ true
    rw [← Category.assoc, scaling_overlap, Category.assoc, RelativeP1.overlap_square,
      ← Category.assoc, ← scaling_overlap, Category.assoc]
  intro b₀ b₁
  cases b₀ <;> cases b₁
  · have he : pullback.fst (RelativeP1.polynomialChart K R ρ false)
        (RelativeP1.polynomialChart K R ρ false) = pullback.snd _ _ :=
      (cancel_mono _).mp pullback.condition
    rw [he]
  · exact NonzeroProjectiveLine.bool_overlap_compatible _ _ _ _ _ _
      (RelativeP1.overlap_isPullback K R ρ).flip h
  · exact NonzeroProjectiveLine.bool_overlap_compatible _ _ _ _ _ _
      (RelativeP1.overlap_isPullback K R ρ) h.symm
  · have he : pullback.fst (RelativeP1.polynomialChart K R ρ true)
        (RelativeP1.polynomialChart K R ρ true) = pullback.snd _ _ :=
      (cancel_mono _).mp pullback.condition
    rw [he]

def scaling : RelativeP1.Line K R ρ ⟶ RelativeP1.Line K R ρ :=
  (RelativeP1.twoChartCover K R ρ).glueMorphisms (scalingLocal K R ρ c)
    (scalingLocals_compatible K R ρ c)

@[reassoc] theorem polynomialChart_scaling (b : Bool) : RelativeP1.polynomialChart K R ρ b ≫
    scaling K R ρ c = (scalingChartIso R c b).hom ≫ RelativeP1.polynomialChart K R ρ b :=
  (RelativeP1.twoChartCover K R ρ).ι_glueMorphisms _ _ b

theorem polynomialScale_inv : UnitConicP1.scale R c⁻¹ = (UnitConicP1.scale R c).symm := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Polynomial.algHom_ext
  change UnitConicP1.scale R c⁻¹ X = (UnitConicP1.scale R c).symm X
  rw [UnitConicP1.scale_X, UnitConicP1.scale_symm_X]

theorem scalingChartIso_inv (b : Bool) :
    scalingChartIso R c⁻¹ b = (scalingChartIso R c b).symm := by
  have he : UnitConicP1.scaleIso R c⁻¹ = (UnitConicP1.scaleIso R c).symm := by
    unfold UnitConicP1.scaleIso
    rw [polynomialScale_inv]
    rfl
  cases b <;> simp only [scalingChartIso, Bool.false_eq_true, ite_false, ite_true, he,
    Iso.symm_symm_eq]

theorem scaling_inverse : scaling K R ρ c ≫ scaling K R ρ c⁻¹ = 𝟙 _ := by
  apply (RelativeP1.twoChartCover K R ρ).hom_ext
  intro b
  change Bool at b
  change RelativeP1.polynomialChart K R ρ b ≫ _ = RelativeP1.polynomialChart K R ρ b ≫ _
  rw [← Category.assoc, polynomialChart_scaling, Category.assoc,
    polynomialChart_scaling, scalingChartIso_inv, Iso.symm_hom, Iso.hom_inv_id_assoc,
    Category.comp_id]

def relativeScalingIso : RelativeP1.Line K R ρ ≅ RelativeP1.Line K R ρ :=
  ⟨scaling K R ρ c, scaling K R ρ c⁻¹, scaling_inverse K R ρ c,
    by simpa only [inv_inv] using scaling_inverse K R ρ c⁻¹⟩

@[reassoc] theorem relativeScaling_ground : (relativeScalingIso K R ρ c).hom ≫
    RelativeP1.toBase K R ρ = RelativeP1.toBase K R ρ := by
  apply (RelativeP1.twoChartCover K R ρ).hom_ext
  intro b
  change Bool at b
  change RelativeP1.polynomialChart K R ρ b ≫ scaling K R ρ c ≫
    RelativeP1.toBase K R ρ = RelativeP1.polynomialChart K R ρ b ≫ RelativeP1.toBase K R ρ
  rw [← Category.assoc, polynomialChart_scaling, Category.assoc,
    RelativeP1.polynomialChart_ground]
  cases b
  · exact UnitConicP1.scale_ground R c
  · exact UnitConicP1.scale_inv_ground R c

@[reassoc] theorem relativeScaling_point (b : Bool) (r : R) : point K R ρ b r ≫
    (relativeScalingIso K R ρ c).hom = point K R ρ b ((if b then (↑c⁻¹ : R) else c) * r) := by
  change (Spec.map _ ≫ RelativeP1.polynomialChart K R ρ b) ≫ scaling K R ρ c = _
  rw [Category.assoc, polynomialChart_scaling, ← Category.assoc]
  unfold point
  congr 1
  cases b
  · change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (UnitConicP1.scale R c).toRingHom) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro d
      change Polynomial.eval r (UnitConicP1.scale R c (C d)) = _
      have hd : UnitConicP1.scale R c (C d) = C d := (UnitConicP1.scale R c).commutes d
      rw [hd]
      simp
    · change Polynomial.eval r (UnitConicP1.scale R c X) = _
      rw [UnitConicP1.scale_X]
      simp
  · change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (UnitConicP1.scale R c).symm.toRingHom) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro d
      change Polynomial.eval r ((UnitConicP1.scale R c).symm (C d)) = _
      have hd : (UnitConicP1.scale R c).symm (C d) = C d := (UnitConicP1.scale R c).symm.commutes d
      rw [hd]
      simp
    · change Polynomial.eval r ((UnitConicP1.scale R c).symm X) = _
      rw [UnitConicP1.scale_symm_X]
      simp

end WP.Geometry.P1AffineSymmetries
