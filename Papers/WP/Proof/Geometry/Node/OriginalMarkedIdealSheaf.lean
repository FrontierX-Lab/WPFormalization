import Papers.WP.Proof.Geometry.Node.OriginalMarkedCartierCharts
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! The actual evaluation-kernel module sheaf of the four ORIGINAL sections over D(T−1). -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.OriginalMarkedCartier
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ProjectiveMarkedSmoothing ProjectiveSmoothingSections Scheme.IdealSheafData
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveZeroFiber
  WP.Geometry.ProjectiveMarkedSmoothing

universe u
variable (K : Type u) [Field K]

def markedBaseIso : OpenBase K ≅ Spec (CommRingCat.of (markedBaseRing K)) :=
  basicOpenIsoSpecAway (R := CommRingCat.of (Polynomial K)) (X - 1 : Polynomial K)

@[reassoc] theorem markedBaseIso_hom_base :
    (markedBaseIso K).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (markedBaseRing K))) =
        baseEmbedding K :=
  basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of (Polynomial K)) _

@[reassoc] theorem markedBaseIso_inv_base :
    (markedBaseIso K).inv ≫ baseEmbedding K =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (markedBaseRing K))) := by
  rw [← markedBaseIso_hom_base, Iso.inv_hom_id_assoc]

theorem markedSmoothChart_isPullback (b : Bool) :
    IsPullback (smoothChartToPolynomial K b)
      ((smoothChartToFamily K b ≫ structureMorphism K) ≫ (markedBaseIso K).hom)
      (ProjectiveInfinityZero.polynomialBase K)
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (markedBaseRing K)))) := by
  apply (smoothChart_isPullback K b).of_iso (Iso.refl _) (Iso.refl _)
    (markedBaseIso K) (Iso.refl _)
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · exact (markedBaseIso_hom_base K).symm

/-- The ORIGINAL two smooth charts over U, with the unchanged coefficient action. -/
def markedSmoothChartIso (b : Bool) :
    SmoothChart K b ≅ Spec (CommRingCat.of (Polynomial (markedBaseRing K))) :=
  (markedSmoothChart_isPullback K b).isoPullback ≪≫
    NonzeroProjectiveLine.genericPolynomialFibreIso (Polynomial K) (markedBaseRing K)

@[reassoc] theorem markedSmoothChartIso_inv_polynomial (b : Bool) :
    (markedSmoothChartIso K b).inv ≫ smoothChartToPolynomial K b =
      Spec.map (CommRingCat.ofHom
        (Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K)))) := by
  rw [markedSmoothChartIso, Iso.trans_inv, Category.assoc,
    IsPullback.isoPullback_inv_fst]
  exact NonzeroProjectiveLine.genericPolynomialFibreIso_inv_fst _ _

@[reassoc] theorem markedSmoothChartIso_inv_ground (b : Bool) :
    (markedSmoothChartIso K b).inv ≫ smoothChartToFamily K b ≫ structureMorphism K ≫
        (markedBaseIso K).hom =
      Spec.map (CommRingCat.ofHom
        (algebraMap (markedBaseRing K) (Polynomial (markedBaseRing K)))) := by
  change (markedSmoothChartIso K b).inv ≫
    ((smoothChartToFamily K b ≫ structureMorphism K) ≫ (markedBaseIso K).hom) = _
  rw [markedSmoothChartIso, Iso.trans_inv, Category.assoc,
    IsPullback.isoPullback_inv_snd]
  exact NonzeroProjectiveLine.genericPolynomialFibreIso_inv_snd _ _

abbrev markedZOpen : (Spec (CommRingCat.of K[X][Y])).Opens :=
  NodeSmoothing.smoothingMorphism K ⁻¹ᵁ baseOpen K

theorem markedZOpen_eq : markedZOpen K =
    PrimeSpectrum.basicOpen (NodeSmoothing.parameterMap K X - 1) := by
  change Spec.map (CommRingCat.ofHom (NodeSmoothing.parameterMap K).toRingHom) ⁻¹ᵁ
    PrimeSpectrum.basicOpen (X - 1 : Polynomial K) = _
  rw [SpecMap_preimage_basicOpen]
  congr 1
  exact map_sub (NodeSmoothing.parameterMap K) X 1 |>.trans (by rw [map_one])

def markedZOpenIso : (markedZOpen K).toScheme ≅ Spec (CommRingCat.of (markedZRing K)) :=
  (Spec (CommRingCat.of K[X][Y])).isoOfEq (markedZOpen_eq K) ≪≫
    basicOpenIsoSpecAway (R := CommRingCat.of K[X][Y])
      (NodeSmoothing.parameterMap K X - 1)

def markedZOpenToFamily : (markedZOpen K).toScheme ⟶ Family K :=
  pullback.lift ((markedZOpen K).ι ≫ ProjectiveZeroFiber.familyZEmbedding K)
    (NodeSmoothing.smoothingMorphism K ∣_ baseOpen K) (by
      rw [Category.assoc, ProjectiveZeroFiber.familyZEmbedding_base]
      exact (morphismRestrict_ι (NodeSmoothing.smoothingMorphism K) (baseOpen K)).symm)

@[reassoc] theorem markedZOpenToFamily_total : markedZOpenToFamily K ≫ toTotal K =
    (markedZOpen K).ι ≫ ProjectiveZeroFiber.familyZEmbedding K := pullback.lift_fst _ _ _

@[reassoc] theorem markedZOpenToFamily_ground :
    markedZOpenToFamily K ≫ structureMorphism K =
      NodeSmoothing.smoothingMorphism K ∣_ baseOpen K := pullback.lift_snd _ _ _

theorem markedZOpenToFamily_isPullback :
    IsPullback (markedZOpen K).ι (markedZOpenToFamily K)
      (ProjectiveZeroFiber.familyZEmbedding K) (toTotal K) := by
  apply IsPullback.of_bot ?_ (markedZOpenToFamily_total K).symm
    (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K) (baseEmbedding K))
  change IsPullback (markedZOpen K).ι
    (markedZOpenToFamily K ≫ structureMorphism K)
    (ProjectiveZeroFiber.familyZEmbedding K ≫ ProjectiveSmoothing.structureMorphism K)
    (baseEmbedding K)
  rw [markedZOpenToFamily_ground, ProjectiveZeroFiber.familyZEmbedding_base]
  exact (isPullback_morphismRestrict (NodeSmoothing.smoothingMorphism K) (baseOpen K)).flip

instance markedZOpenToFamily_open : IsOpenImmersion (markedZOpenToFamily K) :=
  MorphismProperty.of_isPullback (markedZOpenToFamily_isPullback K) inferInstance

def markedZChart : Spec (CommRingCat.of (markedZRing K)) ⟶ Family K :=
  (markedZOpenIso K).inv ≫ markedZOpenToFamily K

instance markedZChart_open : IsOpenImmersion (markedZChart K) := by
  dsimp only [markedZChart]
  infer_instance

@[reassoc] theorem markedZChart_total : markedZChart K ≫ toTotal K =
    Spec.map (CommRingCat.ofHom (algebraMap K[X][Y] (markedZRing K))) ≫
      ProjectiveZeroFiber.familyZEmbedding K := by
  rw [markedZChart, Category.assoc, markedZOpenToFamily_total, ← Category.assoc]
  congr 1
  rw [markedZOpenIso, Iso.trans_inv, Category.assoc,
    Scheme.isoOfEq_inv_ι]
  exact IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

theorem markedZChart_range : (markedZChart K).opensRange =
    toTotal K ⁻¹ᵁ ProjectiveSmoothing.zChart K := by
  change ((markedZOpenIso K).inv ≫ markedZOpenToFamily K).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  have h := markedZOpenToFamily_isPullback K
  apply TopologicalSpace.Opens.ext
  change Set.range (markedZOpenToFamily K) = _
  have he : (markedZOpenToFamily K : (markedZOpen K).toScheme → Family K) =
      (pullback.snd (ProjectiveZeroFiber.familyZEmbedding K) (toTotal K)) ∘
        h.isoPullback.hom := by
    funext x
    exact (congrArg (fun f => f x) h.isoPullback_hom_snd).symm
  have hs : Function.Surjective h.isoPullback.hom := h.isoPullback.hom.homeomorph.surjective
  rw [he, Set.range_comp, Set.range_eq_univ.mpr hs,
    Set.image_univ, IsOpenImmersion.range_pullbackSnd]
  exact congrArg (fun U : (ProjectiveSmoothing.totalScheme K).Opens =>
    (toTotal K ⁻¹ᵁ U : Set (Family K))) (ProjectiveZeroFiber.familyZEmbedding_range K)

instance toTotal_open : IsOpenImmersion (toTotal K) := by
  let : IsOpenImmersion (baseEmbedding K) := by
    dsimp only [baseEmbedding]
    infer_instance
  change IsOpenImmersion (pullback.fst _ _)
  infer_instance

def markedPolynomialChart (b : Bool) :
    Spec (CommRingCat.of (Polynomial (markedBaseRing K))) ⟶ Family K :=
  (markedSmoothChartIso K b).inv ≫ smoothChartToFamily K b

instance markedPolynomialChart_open (b : Bool) : IsOpenImmersion (markedPolynomialChart K b) := by
  dsimp only [markedPolynomialChart]
  infer_instance

@[reassoc] theorem markedPolynomialChart_total (b : Bool) :
    markedPolynomialChart K b ≫ toTotal K =
      Spec.map (CommRingCat.ofHom
        (Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K)))) ≫
          ProjectiveZeroFiber.familyInfinityEmbedding K b := by
  change ((markedSmoothChartIso K b).inv ≫ pullback.fst _ _) ≫ toTotal K = _
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  change ((markedSmoothChartIso K b).inv ≫ smoothChartToPolynomial K b) ≫ _ = _
  rw [markedSmoothChartIso_inv_polynomial]

@[reassoc] theorem markedPolynomialChart_ground (b : Bool) :
    markedPolynomialChart K b ≫ structureMorphism K =
      Spec.map (CommRingCat.ofHom
        (algebraMap (markedBaseRing K) (Polynomial (markedBaseRing K)))) ≫
          (markedBaseIso K).inv := by
  apply (cancel_mono (markedBaseIso K).hom).mp
  rw [markedPolynomialChart, Category.assoc, Category.assoc,
    markedSmoothChartIso_inv_ground, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem markedPolynomialChart_range (b : Bool) :
    (markedPolynomialChart K b).opensRange =
      toTotal K ⁻¹ᵁ ProjectiveZeroFiber.familyInfinityOpen K b := by
  change ((markedSmoothChartIso K b).inv ≫ smoothChartToFamily K b).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, smoothChart_range]

@[reassoc] theorem markedPolynomialChart_zero (b : Bool) :
    Spec.map (CommRingCat.ofHom (evalRingHom (0 : markedBaseRing K))) ≫
        markedPolynomialChart K b =
      (markedBaseIso K).inv ≫ mark K (if b then 1 else 0) := by
  apply (cancel_mono (toTotal K)).mp
  rw [Category.assoc, markedPolynomialChart_total, ← Category.assoc, ← Spec.map_comp,
    Category.assoc, mark_fst, ← Category.assoc, markedBaseIso_inv_base]
  have he : CommRingCat.ofHom
      (Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K))) ≫
        CommRingCat.ofHom (evalRingHom (0 : markedBaseRing K)) =
      CommRingCat.ofHom (evalRingHom (0 : Polynomial K)) ≫
        CommRingCat.ofHom (algebraMap (Polynomial K) (markedBaseRing K)) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      simp
    · simp
  rw [he, Spec.map_comp, Category.assoc]
  congr 1
  cases b <;> rfl

def movingActiveCoordinate (b d : Bool) : Polynomial K :=
  if b then (if d then X else 1) else (if d then 1 else X)

def markedMovingPoint {A : Type u} [CommRing A] (φ : markedBaseRing K →+* A) (d : Bool) :
    Spec (CommRingCat.of A) ⟶ Family K :=
  (Spec.map (CommRingCat.ofHom φ) ≫ (markedBaseIso K).inv) ≫ mark K (if d then 3 else 2)

@[reassoc] theorem markedMovingPoint_total {A : Type u} [CommRing A]
    (φ : markedBaseRing K →+* A) (d : Bool) :
    markedMovingPoint K φ d ≫ toTotal K =
      Spec.map (CommRingCat.ofHom
        (φ.comp (algebraMap (Polynomial K) (markedBaseRing K)))) ≫ movingSection K d := by
  rw [markedMovingPoint, Category.assoc, mark_fst, Category.assoc,
    markedBaseIso_inv_base_assoc, ← Spec.map_comp_assoc]
  congr 1
  cases d <;> rfl

theorem markedMovingPoint_preimage_chart {A : Type u} [CommRing A]
    (φ : markedBaseRing K →+* A) (b d : Bool) :
    markedMovingPoint K φ d ⁻¹ᵁ (markedPolynomialChart K b).opensRange =
      PrimeSpectrum.basicOpen (φ (algebraMap (Polynomial K) (markedBaseRing K)
        (movingActiveCoordinate K b d))) := by
  have h : movingSection K d ⁻¹ᵁ ProjectiveZeroFiber.familyInfinityOpen K b =
      PrimeSpectrum.basicOpen (movingActiveCoordinate K b d) := by
    change movingSection K d ⁻¹ᵁ
      ProjectiveSmoothing.standardChart K (ProjectiveNodeComponents.activeIndex b) = _
    rw [movingSection_preimage_chart]
    cases b <;> rfl
  rw [markedPolynomialChart_range, ← Scheme.Hom.comp_preimage, markedMovingPoint_total,
    Scheme.Hom.comp_preimage, h, SpecMap_preimage_basicOpen]
  rfl

/-- A genuine lift through the original open chart, on exactly its actual unit locus. -/
def markedMovingChartLift {A : Type u} [CommRing A] (φ : markedBaseRing K →+* A)
    (b d : Bool) (hu : IsUnit (φ (algebraMap (Polynomial K) (markedBaseRing K)
      (movingActiveCoordinate K b d)))) :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (Polynomial (markedBaseRing K))) :=
  IsOpenImmersion.lift (markedPolynomialChart K b) (markedMovingPoint K φ d) (by
    rintro x ⟨y, rfl⟩
    change y ∈ markedMovingPoint K φ d ⁻¹ᵁ (markedPolynomialChart K b).opensRange
    rw [markedMovingPoint_preimage_chart]
    exact y.asIdeal.notMem_of_isUnit hu)

@[reassoc] theorem markedMovingChartLift_original {A : Type u} [CommRing A]
    (φ : markedBaseRing K →+* A) (b d : Bool) (hu) :
    markedMovingChartLift K φ b d hu ≫ markedPolynomialChart K b = markedMovingPoint K φ d :=
  IsOpenImmersion.lift_fac _ _ _

theorem markedMovingChartLift_ground {A : Type u} [CommRing A]
    (φ : markedBaseRing K →+* A) (b d : Bool) (hu) :
    markedMovingChartLift K φ b d hu ≫
      Spec.map (CommRingCat.ofHom (algebraMap (markedBaseRing K)
        (Polynomial (markedBaseRing K)))) = Spec.map (CommRingCat.ofHom φ) := by
  apply (cancel_mono (markedBaseIso K).inv).mp
  rw [Category.assoc, ← markedPolynomialChart_ground, ← Category.assoc,
    markedMovingChartLift_original, markedMovingPoint, Category.assoc, mark_snd,
    Category.comp_id]

def markedMovingChartEvaluation {A : Type u} [CommRing A] (φ : markedBaseRing K →+* A)
    (b d : Bool) (hu : IsUnit (φ (algebraMap (Polynomial K) (markedBaseRing K)
      (movingActiveCoordinate K b d)))) : Polynomial (markedBaseRing K) →+* A :=
  (Spec.preimage (markedMovingChartLift K φ b d hu)).hom

theorem markedMovingChartEvaluation_C {A : Type u} [CommRing A]
    (φ : markedBaseRing K →+* A) (b d : Bool) (hu) (r : markedBaseRing K) :
    markedMovingChartEvaluation K φ b d hu (C r) = φ r := by
  have h := markedMovingChartLift_ground K φ b d hu
  rw [← Spec.map_preimage (markedMovingChartLift K φ b d hu), ← Spec.map_comp] at h
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) r

theorem markedMovingChartEvaluation_relation {A : Type u} [CommRing A]
    (φ : markedBaseRing K →+* A) (b d : Bool) (hu) :
    markedMovingChartEvaluation K φ b d hu X *
      φ (algebraMap (Polynomial K) (markedBaseRing K) (movingActiveCoordinate K b d)) = 1 := by
  have h := congrArg (fun f => f ≫ toTotal K) (markedMovingChartLift_original K φ b d hu)
  rw [Category.assoc, markedPolynomialChart_total, markedMovingPoint_total,
    ← Category.assoc, ← Spec.map_preimage (markedMovingChartLift K φ b d hu),
    ← Spec.map_comp, movingSection, ← Category.assoc, ← Spec.map_comp] at h
  have he := moving_chart_coordinate_relation K
    (φ.comp (algebraMap (Polynomial K) (markedBaseRing K))) b d
    ((markedMovingChartEvaluation K φ b d hu).comp
      (Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K)))) h
  simpa only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
    movingActiveCoordinate] using he

theorem markedSafeCoordinate_unit (b : Bool) :
    IsUnit ((RingHom.id (markedBaseRing K))
      (algebraMap (Polynomial K) (markedBaseRing K) (movingActiveCoordinate K b (!b)))) := by
  cases b <;> simp [movingActiveCoordinate]

theorem markedSafeEvaluation_eq (b : Bool) :
    markedMovingChartEvaluation K (RingHom.id (markedBaseRing K)) b (!b)
        (markedSafeCoordinate_unit K b) = evalRingHom (1 : markedBaseRing K) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    simpa only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      RingHom.id_apply] using markedMovingChartEvaluation_C K
        (RingHom.id (markedBaseRing K)) b (!b) (markedSafeCoordinate_unit K b) r
  · have h := markedMovingChartEvaluation_relation K (RingHom.id (markedBaseRing K))
      b (!b) (markedSafeCoordinate_unit K b)
    cases b <;> simpa [movingActiveCoordinate] using h

abbrev markedParameterRing := Localization.Away (markedParameter K)

theorem markedPartialCoordinate_unit (b : Bool) :
    IsUnit (algebraMap (markedBaseRing K) (markedParameterRing K)
      (algebraMap (Polynomial K) (markedBaseRing K) (movingActiveCoordinate K b b))) := by
  have h := IsLocalization.Away.algebraMap_isUnit
    (S := markedParameterRing K) (markedParameter K)
  cases b <;>
    change IsUnit (algebraMap (markedBaseRing K) (markedParameterRing K) (markedParameter K)) <;>
    exact h

theorem markedPartialEvaluation_eq (b : Bool) :
    markedMovingChartEvaluation K (algebraMap (markedBaseRing K) (markedParameterRing K)) b b
        (markedPartialCoordinate_unit K b) = reciprocalEvaluation (markedParameter K) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change markedMovingChartEvaluation K _ _ _ _ (C r) =
      reciprocalEvaluation (markedParameter K) (C r)
    rw [markedMovingChartEvaluation_C, reciprocalEvaluation_C]
  · change markedMovingChartEvaluation K _ _ _ _ X = reciprocalEvaluation (markedParameter K) X
    rw [reciprocalEvaluation_X]
    let e := markedMovingChartEvaluation K
      (algebraMap (markedBaseRing K) (markedParameterRing K)) b b
      (markedPartialCoordinate_unit K b)
    change e X = _
    have h := markedMovingChartEvaluation_relation K
      (algebraMap (markedBaseRing K) (markedParameterRing K)) b b
      (markedPartialCoordinate_unit K b)
    have hc : movingActiveCoordinate K b b = X := by cases b <;> rfl
    rw [hc] at h
    have h' : e X *
        algebraMap (markedBaseRing K) (markedParameterRing K) (markedParameter K) = 1 := h
    calc
      _ = e X *
          (algebraMap (markedBaseRing K) (markedParameterRing K) (markedParameter K) *
            IsLocalization.Away.invSelf (markedParameter K)) := by
        rw [IsLocalization.Away.mul_invSelf, mul_one]
      _ = _ := by rw [← mul_assoc, h', one_mul]

@[reassoc] theorem markedPolynomialChart_one (b : Bool) :
    Spec.map (CommRingCat.ofHom (evalRingHom (1 : markedBaseRing K))) ≫
        markedPolynomialChart K b =
      (markedBaseIso K).inv ≫ mark K (if !b then 3 else 2) := by
  rw [← markedSafeEvaluation_eq K b, markedMovingChartEvaluation]
  change Spec.map (Spec.preimage (markedMovingChartLift K (RingHom.id (markedBaseRing K))
    b (!b) (markedSafeCoordinate_unit K b))) ≫ markedPolynomialChart K b = _
  rw [Spec.map_preimage, markedMovingChartLift_original, markedMovingPoint]
  rw [show CommRingCat.ofHom (RingHom.id (markedBaseRing K)) = 𝟙 _ from rfl,
    Spec.map_id, Category.id_comp]

@[reassoc] theorem markedPolynomialChart_reciprocal (b : Bool) :
    Spec.map (CommRingCat.ofHom (reciprocalEvaluation (markedParameter K))) ≫
        markedPolynomialChart K b =
      (Spec.map (CommRingCat.ofHom
        (algebraMap (markedBaseRing K) (markedParameterRing K))) ≫ (markedBaseIso K).inv) ≫
          mark K (if b then 3 else 2) := by
  rw [← markedPartialEvaluation_eq K b, markedMovingChartEvaluation]
  change Spec.map (Spec.preimage (markedMovingChartLift K
    (algebraMap (markedBaseRing K) (markedParameterRing K)) b b
      (markedPartialCoordinate_unit K b))) ≫ markedPolynomialChart K b = _
  rw [Spec.map_preimage, markedMovingChartLift_original]
  rfl

theorem markedPolynomialChart_reciprocal_isPullback (b : Bool) :
    IsPullback (Spec.map (CommRingCat.ofHom (reciprocalEvaluation (markedParameter K))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (markedBaseRing K) (markedParameterRing K))))
      (markedPolynomialChart K b) ((markedBaseIso K).inv ≫ mark K (if b then 3 else 2)) := by
  apply IsOpenImmersion.isPullback
  · exact (markedPolynomialChart_reciprocal K b).symm
  · have h := markedMovingPoint_preimage_chart K (RingHom.id (markedBaseRing K)) b b
    have hc : movingActiveCoordinate K b b = X := by cases b <;> rfl
    rw [hc] at h
    have he : markedMovingPoint K (RingHom.id (markedBaseRing K)) b =
        (markedBaseIso K).inv ≫ mark K (if b then 3 else 2) := by
      rw [markedMovingPoint, show CommRingCat.ofHom (RingHom.id (markedBaseRing K)) =
        𝟙 _ from rfl, Spec.map_id, Category.id_comp]
    rw [he] at h
    exact h.trans (Scheme.Hom.opensRange_localizationAway
      (R := CommRingCat.of (markedBaseRing K)) (markedParameter K)).symm

@[reassoc] theorem markedMovingMap_original (b : Bool) :
    Spec.map (CommRingCat.ofHom (markedMovingMap K b)) ≫ markedZChart K =
      (markedBaseIso K).inv ≫ mark K (if b then 3 else 2) := by
  apply (cancel_mono (toTotal K)).mp
  rw [Category.assoc, markedZChart_total, ← Category.assoc, ← Spec.map_comp,
    Category.assoc, mark_fst, ← Category.assoc, markedBaseIso_inv_base]
  have he : CommRingCat.ofHom (algebraMap K[X][Y] (markedZRing K)) ≫
      CommRingCat.ofHom (markedMovingMap K b) =
        CommRingCat.ofHom (movingPlaneMap K b).toRingHom ≫
          CommRingCat.ofHom (algebraMap (Polynomial K) (markedBaseRing K)) :=
    congrArg CommRingCat.ofHom (markedMovingMap_algebraMap K b)
  rw [he, Spec.map_comp, Category.assoc]
  congr 1
  cases b <;> rfl

theorem markedMovingMap_isPullback (b : Bool) :
    IsPullback (Spec.map (CommRingCat.ofHom (markedMovingMap K b)))
      (markedBaseIso K).inv (markedZChart K) (mark K (if b then 3 else 2)) :=
  (IsPullback.of_horiz_isIso_mono
    (show CommSq (markedBaseIso K).inv
      (Spec.map (CommRingCat.ofHom (markedMovingMap K b)))
      (mark K (if b then 3 else 2)) (markedZChart K) from
        ⟨(markedMovingMap_original K b).symm⟩)).flip

instance mark_closedImmersion (i : Fin 4) : IsClosedImmersion (mark K i) := by
  let : IsProper (structureMorphism K) := structureMorphism_proper K
  let : IsClosedImmersion (mark K i ≫ structureMorphism K) := by
    rw [mark_snd]
    infer_instance
  exact IsClosedImmersion.of_comp (mark K i) (structureMorphism K)

theorem kernel_comap_of_isPullback {S T U V : Scheme} (f : S ⟶ T) (i : V ⟶ T)
    (f' : U ⟶ V) (j : U ⟶ S) [IsClosedImmersion f] (h : IsPullback f' j i f) :
    f.ker.comap i = f'.ker := by
  rw [← ker_fst_of_isClosedImmersion, ← h.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

theorem markedPolynomialChart_zero_idealData (b : Bool) :
    (mark K (if b then 1 else 0)).ker.comap (markedPolynomialChart K b) =
      (Spec.map (CommRingCat.ofHom (evalRingHom (0 : markedBaseRing K)))).ker := by
  apply kernel_comap_of_isPullback
    (mark K (if b then 1 else 0)) (markedPolynomialChart K b) _ (markedBaseIso K).inv
  exact (IsPullback.of_horiz_isIso_mono
    (show CommSq (markedBaseIso K).inv
      (Spec.map (CommRingCat.ofHom (evalRingHom (0 : markedBaseRing K))))
      (mark K (if b then 1 else 0)) (markedPolynomialChart K b) from
        ⟨(markedPolynomialChart_zero K b).symm⟩)).flip

theorem markedPolynomialChart_one_idealData (b : Bool) :
    (mark K (if !b then 3 else 2)).ker.comap (markedPolynomialChart K b) =
      (Spec.map (CommRingCat.ofHom (evalRingHom (1 : markedBaseRing K)))).ker := by
  apply kernel_comap_of_isPullback
    (mark K (if !b then 3 else 2)) (markedPolynomialChart K b) _ (markedBaseIso K).inv
  exact (IsPullback.of_horiz_isIso_mono
    (show CommSq (markedBaseIso K).inv
      (Spec.map (CommRingCat.ofHom (evalRingHom (1 : markedBaseRing K))))
      (mark K (if !b then 3 else 2)) (markedPolynomialChart K b) from
        ⟨(markedPolynomialChart_one K b).symm⟩)).flip

theorem markedPolynomialChart_reciprocal_idealData (b : Bool) :
    (mark K (if b then 3 else 2)).ker.comap (markedPolynomialChart K b) =
      (Spec.map (CommRingCat.ofHom (reciprocalEvaluation (markedParameter K)))).ker := by
  calc
    _ = ((markedBaseIso K).inv ≫ mark K (if b then 3 else 2)).ker.comap
        (markedPolynomialChart K b) := by rw [Scheme.Hom.ker_comp_of_isIso]
    _ = _ := kernel_comap_of_isPullback _ _ _ _
      (markedPolynomialChart_reciprocal_isPullback K b)

theorem infinity_opposite_preimage_chart (b : Bool) :
    mark K (if b then 0 else 1) ⁻¹ᵁ (markedPolynomialChart K b).opensRange = ⊥ := by
  rw [markedPolynomialChart_range, ← Scheme.Hom.comp_preimage, mark_fst,
    Scheme.Hom.comp_preimage]
  cases b
  · change baseEmbedding K ⁻¹ᵁ
      (infinitySection K true ⁻¹ᵁ ProjectiveSmoothing.standardChart K 0) = ⊥
    rw [infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]
  · change baseEmbedding K ⁻¹ᵁ
      (infinitySection K false ⁻¹ᵁ ProjectiveSmoothing.standardChart K 1) = ⊥
    rw [infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]

theorem infinity_opposite_chart_idealData (b : Bool) :
    (mark K (if b then 0 else 1)).ker.comap (markedPolynomialChart K b) = ⊤ := by
  have hd : Disjoint (Set.range (markedPolynomialChart K b))
      (Set.range (mark K (if b then 0 else 1))) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a, rfl⟩ ⟨z, hz⟩
    have h : z ∈ mark K (if b then 0 else 1) ⁻¹ᵁ (markedPolynomialChart K b).opensRange :=
      ⟨a, hz.symm⟩
    rw [infinity_opposite_preimage_chart] at h
    exact h
  let := Scheme.isEmpty_pullback (markedPolynomialChart K b) (mark K (if b then 0 else 1)) hd
  rw [← ker_fst_of_isClosedImmersion, Scheme.ker_eq_top_of_isEmpty]

theorem infinity_mark_preimage_Z (b : Bool) :
    mark K (if b then 1 else 0) ⁻¹ᵁ (markedZChart K).opensRange = ⊥ := by
  rw [markedZChart_range, ← Scheme.Hom.comp_preimage, mark_fst,
    Scheme.Hom.comp_preimage]
  cases b
  · change baseEmbedding K ⁻¹ᵁ
      (infinitySection K false ⁻¹ᵁ ProjectiveSmoothing.standardChart K 2) = ⊥
    rw [infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]
  · change baseEmbedding K ⁻¹ᵁ
      (infinitySection K true ⁻¹ᵁ ProjectiveSmoothing.standardChart K 2) = ⊥
    rw [infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]

theorem infinity_mark_Z_ker (b : Bool) :
    (mark K (if b then 1 else 0)).ker.comap (markedZChart K) = ⊤ := by
  have hd : Disjoint (Set.range (markedZChart K))
      (Set.range (mark K (if b then 1 else 0))) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a, rfl⟩ ⟨z, hz⟩
    have h : z ∈ mark K (if b then 1 else 0) ⁻¹ᵁ (markedZChart K).opensRange :=
      ⟨a, hz.symm⟩
    rw [infinity_mark_preimage_Z] at h
    exact h
  let := Scheme.isEmpty_pullback (markedZChart K) (mark K (if b then 1 else 0)) hd
  rw [← ker_fst_of_isClosedImmersion, Scheme.ker_eq_top_of_isEmpty]

theorem markedMovingMap_idealData (b : Bool) :
    (mark K (if b then 3 else 2)).ker.comap (markedZChart K) =
      (Spec.map (CommRingCat.ofHom (markedMovingMap K b))).ker := by
  have h := markedMovingMap_isPullback K b
  rw [← ker_fst_of_isClosedImmersion]
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

abbrev familyUnit : (Family K).Modules := SheafOfModules.unit (Family K).ringCatSheaf

abbrev baseUnit : (OpenBase K).Modules := SheafOfModules.unit (OpenBase K).ringCatSheaf

def markedPushforward (i : Fin 4) : (Family K).Modules :=
  (Scheme.Modules.pushforward (mark K i)).obj (baseUnit K)

def markEvaluation (i : Fin 4) : familyUnit K ⟶ markedPushforward K i :=
  SheafOfModules.unitToPushforwardObjUnit (mark K i).toRingCatSheafHom

@[simp] theorem markEvaluation_app (i : Fin 4) (U : (Family K).Opens) (r : Γ(Family K, U)) :
    (markEvaluation K i).app U r = (mark K i).app U r := rfl

abbrev markedEvaluationTarget : (Family K).Modules := ∏ᶜ markedPushforward K

def markedEvaluation : familyUnit K ⟶ markedEvaluationTarget K := Pi.lift (markEvaluation K)

@[reassoc (attr := simp)] theorem markedEvaluation_projection (i : Fin 4) :
    markedEvaluation K ≫ Pi.π (markedPushforward K) i = markEvaluation K i := Pi.lift_comp_π _ _

def markedIdealSheaf : (Family K).Modules := kernel (markedEvaluation K)

abbrev markedIdealInclusion : markedIdealSheaf K ⟶ familyUnit K := kernel.ι (markedEvaluation K)

@[reassoc (attr := simp)] theorem markedIdealInclusion_evaluation :
    markedIdealInclusion K ≫ markedEvaluation K = 0 := kernel.condition _

@[reassoc (attr := simp)] theorem markedIdealInclusion_mark (i : Fin 4) :
    markedIdealInclusion K ≫ markEvaluation K i = 0 := by
  rw [← markedEvaluation_projection, ← Category.assoc, markedIdealInclusion_evaluation]
  exact Limits.zero_comp

/-- The actual universal property, proved from the categorical kernel and the four original maps. -/
def markedIdealLift {M : (Family K).Modules} (f : M ⟶ familyUnit K)
    (hf : ∀ i, f ≫ markEvaluation K i = 0) : M ⟶ markedIdealSheaf K :=
  kernel.lift (markedEvaluation K) f (by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, markedEvaluation_projection, Limits.zero_comp]
    exact hf i)

@[reassoc (attr := simp)] theorem markedIdealLift_inclusion {M : (Family K).Modules}
    (f : M ⟶ familyUnit K) (hf : ∀ i, f ≫ markEvaluation K i = 0) :
    markedIdealLift K f hf ≫ markedIdealInclusion K = f := kernel.lift_ι _ _ _

theorem markedIdealLift_unique {M : (Family K).Modules} (f : M ⟶ familyUnit K)
    (hf : ∀ i, f ≫ markEvaluation K i = 0) (g : M ⟶ markedIdealSheaf K)
    (hg : g ≫ markedIdealInclusion K = f) : g = markedIdealLift K f hf := by
  apply (cancel_mono (markedIdealInclusion K)).mp
  rw [hg, markedIdealLift_inclusion]

abbrev familySections (U : (Family K).Opens) : (Family K).Modules ⥤ ModuleCat Γ(Family K, U) :=
  SheafOfModules.evaluation (R := (Family K).ringCatSheaf) (op U)

instance familySections_additive (U : (Family K).Opens) : (familySections K U).Additive := by
  change (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ _).Additive
  infer_instance

instance familySections_preservesLimits (U : (Family K).Opens) :
    PreservesFiniteLimits (familySections K U) := by
  change PreservesFiniteLimits
    (SheafOfModules.evaluation (R := (Family K).ringCatSheaf) (op U))
  infer_instance

/-- Sections of the ORIGINAL module-sheaf kernel are the actual linear kernel on every open. -/
def markedIdealSectionsIso (U : (Family K).Opens) :
    (familySections K U).obj (markedIdealSheaf K) ≅
      ModuleCat.of Γ(Family K, U) (LinearMap.ker ((familySections K U).map
        (markedEvaluation K)).hom) :=
  PreservesKernel.iso (familySections K U) (markedEvaluation K) ≪≫
    ModuleCat.kernelIsoKer ((familySections K U).map (markedEvaluation K))

@[reassoc] theorem markedIdealSectionsIso_inv_inclusion (U : (Family K).Opens) :
    (markedIdealSectionsIso K U).inv ≫
      (familySections K U).map (markedIdealInclusion K) =
        ModuleCat.ofHom (LinearMap.ker ((familySections K U).map
          (markedEvaluation K)).hom).subtype := by
  rw [markedIdealSectionsIso, Iso.trans_inv, Category.assoc, markedIdealInclusion,
    PreservesKernel.iso_inv_ι, ModuleCat.kernelIsoKer_inv_kernel_ι]

/-- Naturality is the actual presheaf restriction of the same kernel inclusion. -/
theorem markedIdealInclusion_restrict {U V : (Family K).Opens} (h : V ≤ U) :
    (markedIdealSheaf K).presheaf.map (homOfLE h).op ≫ (markedIdealInclusion K).app V =
      (markedIdealInclusion K).app U ≫ (familyUnit K).presheaf.map (homOfLE h).op :=
  (markedIdealInclusion K).mapPresheaf.naturality (homOfLE h).op

theorem markEvaluation_restrict (i : Fin 4) {U V : (Family K).Opens} (h : V ≤ U) :
    (familyUnit K).presheaf.map (homOfLE h).op ≫ (markEvaluation K i).app V =
      (markEvaluation K i).app U ≫ (markedPushforward K i).presheaf.map (homOfLE h).op :=
  (markEvaluation K i).mapPresheaf.naturality (homOfLE h).op

def markedEvaluationSectionsIso (U : (Family K).Opens) :
    (familySections K U).obj (markedEvaluationTarget K) ≅
      ModuleCat.of Γ(Family K, U) (∀ i : Fin 4,
        (familySections K U).obj (markedPushforward K i)) :=
  PreservesProduct.iso (familySections K U) (markedPushforward K) ≪≫
    ModuleCat.piIsoPi (fun i => (familySections K U).obj (markedPushforward K i))

theorem markedEvaluationSectionsIso_coordinate (U : (Family K).Opens)
    (r : Γ(Family K, U)) (i : Fin 4) :
    (markedEvaluationSectionsIso K U).hom ((markedEvaluation K).app U r) i =
      (mark K i).app U r := by
  have h : (familySections K U).map (markedEvaluation K) ≫
      (markedEvaluationSectionsIso K U).hom ≫
        ModuleCat.ofHom (LinearMap.proj i) =
        (familySections K U).map (markEvaluation K i) := by
    rw [markedEvaluationSectionsIso, Iso.trans_hom, Category.assoc,
      ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom,
      piComparison_comp_π, ← Functor.map_comp, markedEvaluation_projection]
  exact ConcreteCategory.congr_hom h r

theorem markedEvaluation_zero_iff (U : (Family K).Opens) (r : Γ(Family K, U)) :
    (markedEvaluation K).app U r = 0 ↔ ∀ i : Fin 4, (mark K i).app U r = 0 := by
  constructor
  · intro h i
    rw [← markedEvaluationSectionsIso_coordinate, h, map_zero]
    rfl
  · intro h
    apply (markedEvaluationSectionsIso K U).toLinearEquiv.injective
    change (markedEvaluationSectionsIso K U).hom ((markedEvaluation K).app U r) =
      (markedEvaluationSectionsIso K U).hom 0
    rw [map_zero]
    funext i
    exact (markedEvaluationSectionsIso_coordinate K U r i).trans (h i)

def markedIdealData : (Family K).IdealSheafData := ⨅ i : Fin 4, (mark K i).ker

theorem idealData_comap_iInf_open {S T : Scheme} (j : S ⟶ T) [IsOpenImmersion j]
    {ι : Type*} [Finite ι] (I : ι → T.IdealSheafData) :
    (⨅ i, I i).comap j = ⨅ i, (I i).comap j := by
  ext U
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.comap_iInf]

theorem markedIdealData_infinity (b : Bool) :
    (markedIdealData K).comap (markedPolynomialChart K b) =
      (Spec.map (CommRingCat.ofHom (evalRingHom (0 : markedBaseRing K)))).ker ⊓
        (Spec.map (CommRingCat.ofHom (evalRingHom (1 : markedBaseRing K)))).ker ⊓
          (Spec.map (CommRingCat.ofHom (reciprocalEvaluation (markedParameter K)))).ker := by
  rw [markedIdealData, idealData_comap_iInf_open]
  have hz := markedPolynomialChart_zero_idealData K b
  have hs := markedPolynomialChart_one_idealData K b
  have hp := markedPolynomialChart_reciprocal_idealData K b
  have ho := infinity_opposite_chart_idealData K b
  apply le_antisymm
  · refine le_inf (le_inf ?_ ?_) ?_
    · rw [← hz]; exact iInf_le _ (if b then 1 else 0)
    · rw [← hs]; exact iInf_le _ (if !b then 3 else 2)
    · rw [← hp]; exact iInf_le _ (if b then 3 else 2)
  · apply le_iInf
    intro i
    cases b
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hz hs hp ho
      fin_cases i
      · change _ ≤ (mark K 0).ker.comap (markedPolynomialChart K false)
        rw [hz]; exact inf_le_left.trans inf_le_left
      · change _ ≤ (mark K 1).ker.comap (markedPolynomialChart K false)
        rw [ho]; exact le_top
      · change _ ≤ (mark K 2).ker.comap (markedPolynomialChart K false)
        rw [hp]; exact inf_le_right
      · change _ ≤ (mark K 3).ker.comap (markedPolynomialChart K false)
        rw [hs]; exact inf_le_left.trans inf_le_right
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz hs hp ho
      fin_cases i
      · change _ ≤ (mark K 0).ker.comap (markedPolynomialChart K true)
        rw [ho]; exact le_top
      · change _ ≤ (mark K 1).ker.comap (markedPolynomialChart K true)
        rw [hz]; exact inf_le_left.trans inf_le_left
      · change _ ≤ (mark K 2).ker.comap (markedPolynomialChart K true)
        rw [hs]; exact inf_le_left.trans inf_le_right
      · change _ ≤ (mark K 3).ker.comap (markedPolynomialChart K true)
        rw [hp]; exact inf_le_right

/-- All four original marks on the original Z chart; both infinity preimages are empty. -/
theorem markedIdealData_Z : (markedIdealData K).comap (markedZChart K) =
    (Spec.map (CommRingCat.ofHom (markedMovingMap K false))).ker ⊓
      (Spec.map (CommRingCat.ofHom (markedMovingMap K true))).ker := by
  rw [markedIdealData, idealData_comap_iInf_open]
  have h0 := infinity_mark_Z_ker K false
  have h1 := infinity_mark_Z_ker K true
  have h2 := markedMovingMap_idealData K false
  have h3 := markedMovingMap_idealData K true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h3
  apply le_antisymm
  · rw [← h2, ← h3]
    exact le_inf (iInf_le _ 2) (iInf_le _ 3)
  · apply le_iInf
    intro i
    fin_cases i
    · change _ ≤ (mark K 0).ker.comap (markedZChart K)
      rw [h0]; exact le_top
    · change _ ≤ (mark K 1).ker.comap (markedZChart K)
      rw [h1]; exact le_top
    · change _ ≤ (mark K 2).ker.comap (markedZChart K)
      rw [h2]; exact inf_le_left
    · change _ ≤ (mark K 3).ker.comap (markedZChart K)
      rw [h3]; exact inf_le_right

theorem markedIdealData_mem (U : (Family K).affineOpens) (r : Γ(Family K, U.1)) :
    r ∈ (markedIdealData K).ideal U ↔ ∀ i : Fin 4, (mark K i).app U.1 r = 0 := by
  simp [markedIdealData, Scheme.IdealSheafData.ideal_iInf, Scheme.Hom.ker_apply,
    RingHom.mem_ker]

/-- The actual categorical module kernel has exactly the original scheme-image ideal on affines. -/
theorem markedIdealInclusion_range (U : (Family K).affineOpens) :
    Set.range ((markedIdealInclusion K).app U.1) =
      {r : Γ(Family K, U.1) | r ∈ (markedIdealData K).ideal U} := by
  ext r
  constructor
  · rintro ⟨s, rfl⟩
    apply (markedIdealData_mem K U _).mpr
    apply (markedEvaluation_zero_iff K U.1 _).mp
    have h := congrArg (fun f : markedIdealSheaf K ⟶ markedEvaluationTarget K => f.app U.1 s)
      (markedIdealInclusion_evaluation K)
    exact h
  · intro hr
    have hz : (markedEvaluation K).app U.1 r = 0 :=
      (markedEvaluation_zero_iff K U.1 r).mpr ((markedIdealData_mem K U r).mp hr)
    let v : LinearMap.ker ((familySections K U.1).map (markedEvaluation K)).hom := ⟨r, hz⟩
    refine ⟨(markedIdealSectionsIso K U.1).inv v, ?_⟩
    exact ConcreteCategory.congr_hom (markedIdealSectionsIso_inv_inclusion K U.1) v

theorem specMap_kernel_top (R S : CommRingCat) (f : R ⟶ S) :
    (Spec.map f).ker.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩ =
      (RingHom.ker f.hom).comap (Scheme.ΓSpecIso R).hom.hom := by
  rw [Scheme.Hom.ker_apply]
  change RingHom.ker (Spec.map f).appTop.hom = _
  rw [← RingHom.ker_equiv_comp (Spec.map f).appTop.hom
    (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv]
  change RingHom.ker (((Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom).hom) = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

theorem span_comap_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (a : S) :
    (Ideal.span {a}).comap e.toRingHom = Ideal.span {e.symm a} := by
  have h : (Ideal.span {e.symm a}).map e.toRingHom = Ideal.span {a} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (e.symm a)} = _
    rw [e.apply_symm_apply]
  rw [← h]
  exact Ideal.comap_map_of_bijective (f := e.toRingHom) (I := Ideal.span {e.symm a}) e.bijective

/-- The original scheme-image ideal is genuinely principal on the actual U Z-chart. -/
theorem markedIdealData_Z_top :
    ((markedIdealData K).comap (markedZChart K)).ideal
        ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (markedZRing K)))⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).inv
        (algebraMap K[X][Y] (markedZRing K) (zNumerator K))} := by
  rw [markedIdealData_Z, Scheme.IdealSheafData.ideal_inf]
  change (Spec.map (CommRingCat.ofHom (markedMovingMap K false))).ker.ideal _ ⊓
    (Spec.map (CommRingCat.ofHom (markedMovingMap K true))).ker.ideal _ = _
  rw [specMap_kernel_top, specMap_kernel_top, ← Ideal.comap_inf]
  change (RingHom.ker (markedMovingMap K false) ⊓ RingHom.ker (markedMovingMap K true)).comap
    (Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).hom.hom = _
  rw [markedMovingMap_joint_kernel]
  exact span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).commRingCatIsoToRingEquiv _

theorem markedIdealData_infinity_top (b : Bool) :
    ((markedIdealData K).comap (markedPolynomialChart K b)).ideal
        ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (Polynomial (markedBaseRing K))))⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).inv
        (infinityNumerator (markedParameter K))} := by
  rw [markedIdealData_infinity, Scheme.IdealSheafData.ideal_inf]
  rw [Scheme.IdealSheafData.ideal_inf]
  change ((Spec.map (CommRingCat.ofHom (evalRingHom (0 : markedBaseRing K)))).ker.ideal _ ⊓
    (Spec.map (CommRingCat.ofHom (evalRingHom (1 : markedBaseRing K)))).ker.ideal _) ⊓
      (Spec.map (CommRingCat.ofHom (reciprocalEvaluation (markedParameter K)))).ker.ideal _ = _
  rw [specMap_kernel_top, specMap_kernel_top, specMap_kernel_top,
    ← Ideal.comap_inf, ← Ideal.comap_inf]
  change (RingHom.ker (evalRingHom (0 : markedBaseRing K)) ⊓
    RingHom.ker (evalRingHom (1 : markedBaseRing K)) ⊓
      RingHom.ker (reciprocalEvaluation (markedParameter K))).comap
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).hom.hom = _
  rw [infinity_joint_kernel _ (markedParameter_sub_one_unit K)]
  exact span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).commRingCatIsoToRingEquiv _

abbrev chartMarkedIdeal {S : Scheme} (j : S ⟶ Family K) [IsOpenImmersion j] :=
  (markedIdealSheaf K).restrict j

def chartMarkedInclusion {S : Scheme} (j : S ⟶ Family K) [IsOpenImmersion j] :
    chartMarkedIdeal K j ⟶ SheafOfModules.unit S.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor j).map (markedIdealInclusion K) ≫
    (Scheme.Modules.restrictUnitIso j).hom

theorem chartMarkedInclusion_app {S : Scheme} (j : S ⟶ Family K) [IsOpenImmersion j]
    (U : S.Opens) (s : Γ(chartMarkedIdeal K j, U)) :
    (chartMarkedInclusion K j).app U s =
      (j.appIso U).hom ((markedIdealInclusion K).app (j ''ᵁ U) s) := rfl

theorem chartMarkedInclusion_injective {S : Scheme} (j : S ⟶ Family K)
    [IsOpenImmersion j] (U : S.Opens) :
    Function.Injective ((chartMarkedInclusion K j).app U) := by
  intro a b h
  rw [chartMarkedInclusion_app, chartMarkedInclusion_app] at h
  have h' := (ConcreteCategory.bijective_of_isIso (j.appIso U).hom).1 h
  exact ((ModuleCat.mono_iff_injective
    ((familySections K (j ''ᵁ U)).map (markedIdealInclusion K))).mp inferInstance) h'

/-- Restriction of the actual categorical kernel agrees with the actual pulled-back ideal. -/
theorem chartMarkedInclusion_range {S : Scheme} (j : S ⟶ Family K) [IsOpenImmersion j]
    (U : S.affineOpens) :
    Set.range ((chartMarkedInclusion K j).app U.1) =
      {r : Γ(S, U.1) | r ∈ ((markedIdealData K).comap j).ideal U} := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  ext r
  constructor
  · rintro ⟨s, rfl⟩
    change (j.appIso U.1).inv ((chartMarkedInclusion K j).app U.1 s) ∈
      (markedIdealData K).ideal ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩
    rw [chartMarkedInclusion_app, Iso.hom_inv_id_apply]
    have h : (markedIdealInclusion K).app (j ''ᵁ U.1) s ∈
        Set.range ((markedIdealInclusion K).app (j ''ᵁ U.1)) := ⟨s, rfl⟩
    rw [markedIdealInclusion_range K ⟨_, U.2.image_of_isOpenImmersion j⟩] at h
    exact h
  · intro h
    change (j.appIso U.1).inv r ∈
      (markedIdealData K).ideal ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩ at h
    have h' : (j.appIso U.1).inv r ∈
        Set.range ((markedIdealInclusion K).app (j ''ᵁ U.1)) := by
      rw [markedIdealInclusion_range K ⟨_, U.2.image_of_isOpenImmersion j⟩]
      exact h
    obtain ⟨s, hs⟩ := h'
    refine ⟨s, ?_⟩
    rw [chartMarkedInclusion_app, hs, Iso.inv_hom_id_apply]

abbrev markedZScheme := Spec (CommRingCat.of (markedZRing K))
abbrev markedZKernel := chartMarkedIdeal K (markedZChart K)

def markedZEquation : Γ(markedZScheme K, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).inv
    (algebraMap K[X][Y] (markedZRing K) (zNumerator K))

theorem markedZEquation_regular : IsRegular (markedZEquation K) := by
  apply regular_of_injective (Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).hom.hom
    (ConcreteCategory.bijective_of_isIso _).1
  change IsRegular ((Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).inv _))
  rw [Iso.inv_hom_id_apply]
  exact markedZ_numerator_regular K

theorem markedZGenerator_exists : ∃ s : Γ(markedZKernel K, ⊤),
    (chartMarkedInclusion K (markedZChart K)).app ⊤ s = markedZEquation K := by
  change markedZEquation K ∈ Set.range ((chartMarkedInclusion K (markedZChart K)).app ⊤)
  rw [chartMarkedInclusion_range K (markedZChart K)
    ⟨⊤, isAffineOpen_top (markedZScheme K)⟩, markedIdealData_Z_top]
  exact Ideal.subset_span (Set.mem_singleton _)

def markedZGenerator : Γ(markedZKernel K, ⊤) := (markedZGenerator_exists K).choose

@[simp] theorem markedZGenerator_inclusion :
    (chartMarkedInclusion K (markedZChart K)).app ⊤ (markedZGenerator K) =
      markedZEquation K := (markedZGenerator_exists K).choose_spec

def markedZGeneratorSections : (markedZKernel K).sections :=
  (markedZKernel K).val.sectionsMk (fun U =>
    (markedZKernel K).presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
      (markedZGenerator K)) (by
      intro U V f
      change (markedZKernel K).presheaf.map f
        ((markedZKernel K).presheaf.map (homOfLE le_top).op _) = _
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
      rfl)

/-- The actual multiplication map into the original kernel, with no local-free input. -/
def markedZKernelMap : SheafOfModules.unit (markedZScheme K).ringCatSheaf ⟶ markedZKernel K :=
  (markedZKernel K).unitHomEquiv.symm (markedZGeneratorSections K)

theorem markedZKernelMap_inclusion (U : (markedZScheme K).Opens)
    (r : Γ(markedZScheme K, U)) :
    (chartMarkedInclusion K (markedZChart K)).app U
        ((markedZKernelMap K).val.app (op U) r) =
      r * (markedZScheme K).presheaf.map (homOfLE le_top).op (markedZEquation K) := by
  change (chartMarkedInclusion K (markedZChart K)).app U
    (r • (markedZKernel K).presheaf.map (homOfLE le_top).op (markedZGenerator K)) = _
  rw [Scheme.Modules.Hom.app_smul]
  have h := ConcreteCategory.congr_hom
    ((chartMarkedInclusion K (markedZChart K)).mapPresheaf.naturality
      (homOfLE (show U ≤ ⊤ from le_top)).op) (markedZGenerator K)
  change r * _ = r * _
  congr 1
  rw [← markedZGenerator_inclusion]
  exact h

theorem markedZKernelMap_basicOpen_bijective (f : Γ(markedZScheme K, ⊤)) :
    Function.Bijective ((markedZKernelMap K).val.app
      (op ((markedZScheme K).basicOpen f))) := by
  let U := (markedZScheme K).basicOpen f
  have hr : IsRegular ((markedZScheme K).presheaf.map
      (homOfLE ((markedZScheme K).basicOpen_le f)).op (markedZEquation K)) := by
    have h := (IsSMulRegular.of_isLocalization Γ(markedZScheme K, U)
      (Submonoid.powers f) (markedZEquation_regular K).left.isSMulRegular).isLeftRegular
    exact ⟨h, h.right_of_commute (fun _ => Commute.all _ _)⟩
  constructor
  · intro a b h
    apply hr.right
    have h' := congrArg ((chartMarkedInclusion K (markedZChart K)).app U) h
    change (chartMarkedInclusion K (markedZChart K)).app U
        ((markedZKernelMap K).val.app (op U) a) =
      (chartMarkedInclusion K (markedZChart K)).app U
        ((markedZKernelMap K).val.app (op U) b) at h'
    rw [markedZKernelMap_inclusion, markedZKernelMap_inclusion] at h'
    exact h'
  · intro s
    let a : Γ(markedZScheme K, U) := (chartMarkedInclusion K (markedZChart K)).app U s
    have hs : a ∈
        ((markedIdealData K).comap (markedZChart K)).ideal
          ((markedZScheme K).affineBasicOpen
            (U := ⟨⊤, isAffineOpen_top (markedZScheme K)⟩) f) := by
      have he := chartMarkedInclusion_range K (markedZChart K)
        ((markedZScheme K).affineBasicOpen
          (U := ⟨⊤, isAffineOpen_top (markedZScheme K)⟩) f)
      exact (Set.ext_iff.mp he a).mp ⟨s, rfl⟩
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _
      ⟨⊤, isAffineOpen_top (markedZScheme K)⟩ f, markedIdealData_Z_top,
      Ideal.map_span, Set.image_singleton] at hs
    obtain ⟨r, he⟩ : ∃ r : Γ(markedZScheme K, U), a =
        (markedZScheme K).presheaf.map (homOfLE le_top).op (markedZEquation K) * r :=
      Ideal.mem_span_singleton.mp hs
    refine ⟨r, chartMarkedInclusion_injective K (markedZChart K) U ?_⟩
    rw [markedZKernelMap_inclusion]
    change r * _ = a
    rw [he, mul_comm]

instance markedZKernelMap_isIso : IsIso (markedZKernelMap K) := by
  apply (isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf (markedZScheme K))).mp
  have h : IsIso ((SheafOfModules.toSheaf (markedZScheme K).ringCatSheaf).map
      (markedZKernelMap K)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_basicOpen (markedZScheme K))
    intro f
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (markedZKernelMap_basicOpen_bijective K f)
  change IsIso ((sheafToPresheaf (Opens.grothendieckTopology
    (markedZScheme K)) AddCommGrpCat).map
      ((SheafOfModules.toSheaf (markedZScheme K).ringCatSheaf).map (markedZKernelMap K)))
  infer_instance

/-- Actual local trivialization of the ORIGINAL evaluation-kernel sheaf on the U Z-chart. -/
def markedZKernelIso : SheafOfModules.unit (markedZScheme K).ringCatSheaf ≅ markedZKernel K :=
  asIso (markedZKernelMap K)

abbrev markedInfinityScheme := Spec (CommRingCat.of (Polynomial (markedBaseRing K)))
abbrev markedInfinityKernel (b : Bool) := chartMarkedIdeal K (markedPolynomialChart K b)

def markedInfinityEquation : Γ(markedInfinityScheme K, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).inv
    (infinityNumerator (markedParameter K))

theorem markedInfinityEquation_regular : IsRegular (markedInfinityEquation K) := by
  apply regular_of_injective
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).hom.hom
    (ConcreteCategory.bijective_of_isIso _).1
  change IsRegular ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).inv _))
  rw [Iso.inv_hom_id_apply]
  exact infinityNumerator_regular (markedParameter K)

theorem markedInfinityGenerator_exists (b : Bool) : ∃ s : Γ(markedInfinityKernel K b, ⊤),
    (chartMarkedInclusion K (markedPolynomialChart K b)).app ⊤ s = markedInfinityEquation K := by
  change markedInfinityEquation K ∈
    Set.range ((chartMarkedInclusion K (markedPolynomialChart K b)).app ⊤)
  rw [chartMarkedInclusion_range K (markedPolynomialChart K b)
    ⟨⊤, isAffineOpen_top (markedInfinityScheme K)⟩, markedIdealData_infinity_top]
  exact Ideal.subset_span (Set.mem_singleton _)

def markedInfinityGenerator (b : Bool) : Γ(markedInfinityKernel K b, ⊤) :=
  (markedInfinityGenerator_exists K b).choose

@[simp] theorem markedInfinityGenerator_inclusion (b : Bool) :
    (chartMarkedInclusion K (markedPolynomialChart K b)).app ⊤ (markedInfinityGenerator K b) =
      markedInfinityEquation K := (markedInfinityGenerator_exists K b).choose_spec

def markedInfinityGeneratorSections (b : Bool) : (markedInfinityKernel K b).sections :=
  (markedInfinityKernel K b).val.sectionsMk (fun U =>
    (markedInfinityKernel K b).presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
      (markedInfinityGenerator K b)) (by
      intro U V f
      change (markedInfinityKernel K b).presheaf.map f
        ((markedInfinityKernel K b).presheaf.map (homOfLE le_top).op _) = _
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
      rfl)

/-- The actual multiplication map into the original kernel, with no local-free input. -/
def markedInfinityKernelMap (b : Bool) :
    SheafOfModules.unit (markedInfinityScheme K).ringCatSheaf ⟶ markedInfinityKernel K b :=
  (markedInfinityKernel K b).unitHomEquiv.symm (markedInfinityGeneratorSections K b)

theorem markedInfinityKernelMap_inclusion (b : Bool) (U : (markedInfinityScheme K).Opens)
    (r : Γ(markedInfinityScheme K, U)) :
    (chartMarkedInclusion K (markedPolynomialChart K b)).app U
        ((markedInfinityKernelMap K b).val.app (op U) r) =
      r * (markedInfinityScheme K).presheaf.map (homOfLE le_top).op (markedInfinityEquation K) := by
  change (chartMarkedInclusion K (markedPolynomialChart K b)).app U
    (r • (markedInfinityKernel K b).presheaf.map (homOfLE le_top).op
      (markedInfinityGenerator K b)) = _
  rw [Scheme.Modules.Hom.app_smul]
  have h := ConcreteCategory.congr_hom
    ((chartMarkedInclusion K (markedPolynomialChart K b)).mapPresheaf.naturality
      (homOfLE (show U ≤ ⊤ from le_top)).op) (markedInfinityGenerator K b)
  change r * _ = r * _
  congr 1
  rw [← markedInfinityGenerator_inclusion]
  exact h

theorem markedInfinityKernelMap_basicOpen_bijective (b : Bool) (f : Γ(markedInfinityScheme K, ⊤)) :
    Function.Bijective ((markedInfinityKernelMap K b).val.app
      (op ((markedInfinityScheme K).basicOpen f))) := by
  let U := (markedInfinityScheme K).basicOpen f
  have hr : IsRegular ((markedInfinityScheme K).presheaf.map
      (homOfLE ((markedInfinityScheme K).basicOpen_le f)).op (markedInfinityEquation K)) := by
    have h := (IsSMulRegular.of_isLocalization Γ(markedInfinityScheme K, U)
      (Submonoid.powers f) (markedInfinityEquation_regular K).left.isSMulRegular).isLeftRegular
    exact ⟨h, h.right_of_commute (fun _ => Commute.all _ _)⟩
  constructor
  · intro a c h
    apply hr.right
    have h' := congrArg ((chartMarkedInclusion K (markedPolynomialChart K b)).app U) h
    change (chartMarkedInclusion K (markedPolynomialChart K b)).app U
        ((markedInfinityKernelMap K b).val.app (op U) a) =
      (chartMarkedInclusion K (markedPolynomialChart K b)).app U
        ((markedInfinityKernelMap K b).val.app (op U) c) at h'
    rw [markedInfinityKernelMap_inclusion, markedInfinityKernelMap_inclusion] at h'
    exact h'
  · intro s
    let a : Γ(markedInfinityScheme K, U) :=
      (chartMarkedInclusion K (markedPolynomialChart K b)).app U s
    have hs : a ∈
        ((markedIdealData K).comap (markedPolynomialChart K b)).ideal
          ((markedInfinityScheme K).affineBasicOpen
            (U := ⟨⊤, isAffineOpen_top (markedInfinityScheme K)⟩) f) := by
      have he := chartMarkedInclusion_range K (markedPolynomialChart K b)
        ((markedInfinityScheme K).affineBasicOpen
          (U := ⟨⊤, isAffineOpen_top (markedInfinityScheme K)⟩) f)
      exact (Set.ext_iff.mp he a).mp ⟨s, rfl⟩
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _
      ⟨⊤, isAffineOpen_top (markedInfinityScheme K)⟩ f, markedIdealData_infinity_top,
      Ideal.map_span, Set.image_singleton] at hs
    obtain ⟨r, he⟩ : ∃ r : Γ(markedInfinityScheme K, U), a =
        (markedInfinityScheme K).presheaf.map (homOfLE le_top).op (markedInfinityEquation K) * r :=
      Ideal.mem_span_singleton.mp hs
    refine ⟨r, chartMarkedInclusion_injective K (markedPolynomialChart K b) U ?_⟩
    rw [markedInfinityKernelMap_inclusion]
    change r * _ = a
    rw [he, mul_comm]

instance markedInfinityKernelMap_isIso (b : Bool) : IsIso (markedInfinityKernelMap K b) := by
  apply (isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf (markedInfinityScheme K))).mp
  have h : IsIso ((SheafOfModules.toSheaf (markedInfinityScheme K).ringCatSheaf).map
      (markedInfinityKernelMap K b)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_basicOpen (markedInfinityScheme K))
    intro f
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (markedInfinityKernelMap_basicOpen_bijective K b f)
  change IsIso ((sheafToPresheaf (Opens.grothendieckTopology
    (markedInfinityScheme K)) AddCommGrpCat).map
      ((SheafOfModules.toSheaf (markedInfinityScheme K).ringCatSheaf).map
        (markedInfinityKernelMap K b)))
  infer_instance

/-- Actual local trivializations of the original kernel on both U infinity charts. -/
def markedInfinityKernelIso (b : Bool) :
    SheafOfModules.unit (markedInfinityScheme K).ringCatSheaf ≅ markedInfinityKernel K b :=
  asIso (markedInfinityKernelMap K b)

section PrincipalChart
variable {S : Scheme.{u}} [IsAffine S] (j : S ⟶ Family K) [IsOpenImmersion j]
  (q : Γ(S, ⊤))
  (hq : ((markedIdealData K).comap j).ideal ⟨⊤, isAffineOpen_top S⟩ = Ideal.span {q})
  (hr : IsRegular q)

include hq in
theorem principalChartGenerator_exists : ∃ s : Γ(chartMarkedIdeal K j, ⊤),
    (chartMarkedInclusion K j).app ⊤ s = q := by
  change q ∈ Set.range ((chartMarkedInclusion K j).app ⊤)
  rw [chartMarkedInclusion_range K j
    ⟨⊤, isAffineOpen_top (S)⟩, hq]
  exact Ideal.subset_span (Set.mem_singleton _)

def principalChartGenerator : Γ(chartMarkedIdeal K j, ⊤) :=
  (principalChartGenerator_exists K j q hq).choose

@[simp] theorem principalChartGenerator_inclusion :
    (chartMarkedInclusion K j).app ⊤ (principalChartGenerator K j q hq) =
      q := (principalChartGenerator_exists K j q hq).choose_spec

def principalChartGeneratorSections : (chartMarkedIdeal K j).sections :=
  (chartMarkedIdeal K j).val.sectionsMk (fun U =>
    (chartMarkedIdeal K j).presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
      (principalChartGenerator K j q hq)) (by
      intro U V f
      change (chartMarkedIdeal K j).presheaf.map f
        ((chartMarkedIdeal K j).presheaf.map (homOfLE le_top).op _) = _
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
      rfl)

/-- The actual multiplication map into the original kernel, with no local-free input. -/
def principalChartKernelMap : SheafOfModules.unit S.ringCatSheaf ⟶ chartMarkedIdeal K j :=
  (chartMarkedIdeal K j).unitHomEquiv.symm (principalChartGeneratorSections K j q hq)

theorem principalChartKernelMap_inclusion (U : S.Opens)
    (r : Γ(S, U)) :
    (chartMarkedInclusion K j).app U
        ((principalChartKernelMap K j q hq).val.app (op U) r) =
      r * S.presheaf.map (homOfLE le_top).op q := by
  change (chartMarkedInclusion K j).app U
    (r • (chartMarkedIdeal K j).presheaf.map (homOfLE le_top).op
      (principalChartGenerator K j q hq)) = _
  rw [Scheme.Modules.Hom.app_smul]
  have h := ConcreteCategory.congr_hom
    ((chartMarkedInclusion K j).mapPresheaf.naturality
      (homOfLE (show U ≤ ⊤ from le_top)).op) (principalChartGenerator K j q hq)
  change r * _ = r * _
  congr 1
  exact h.trans (congrArg (S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op)
    (principalChartGenerator_inclusion K j q hq))

include hr in
theorem principalChartKernelMap_basicOpen_bijective (f : Γ(S, ⊤)) :
    Function.Bijective ((principalChartKernelMap K j q hq).val.app
      (op (S.basicOpen f))) := by
  let U := S.basicOpen f
  have hr : IsRegular (S.presheaf.map
      (homOfLE (S.basicOpen_le f)).op q) := by
    have h := (IsSMulRegular.of_isLocalization Γ(S, U)
      (Submonoid.powers f) hr.left.isSMulRegular).isLeftRegular
    exact ⟨h, h.right_of_commute (fun _ => Commute.all _ _)⟩
  constructor
  · intro a b h
    apply hr.right
    have h' := congrArg ((chartMarkedInclusion K j).app U) h
    change (chartMarkedInclusion K j).app U
        ((principalChartKernelMap K j q hq).val.app (op U) a) =
      (chartMarkedInclusion K j).app U
        ((principalChartKernelMap K j q hq).val.app (op U) b) at h'
    rw [principalChartKernelMap_inclusion, principalChartKernelMap_inclusion] at h'
    exact h'
  · intro s
    let a : Γ(S, U) := (chartMarkedInclusion K j).app U s
    have hs : a ∈
        ((markedIdealData K).comap j).ideal
          (S.affineBasicOpen
            (U := ⟨⊤, isAffineOpen_top (S)⟩) f) := by
      have he := chartMarkedInclusion_range K j
        (S.affineBasicOpen
          (U := ⟨⊤, isAffineOpen_top (S)⟩) f)
      exact (Set.ext_iff.mp he a).mp ⟨s, rfl⟩
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _
      ⟨⊤, isAffineOpen_top (S)⟩ f, hq,
      Ideal.map_span, Set.image_singleton] at hs
    obtain ⟨r, he⟩ : ∃ r : Γ(S, U), a =
        S.presheaf.map (homOfLE le_top).op q * r :=
      Ideal.mem_span_singleton.mp hs
    refine ⟨r, chartMarkedInclusion_injective K j U ?_⟩
    rw [principalChartKernelMap_inclusion]
    change r * _ = a
    rw [he, mul_comm]

include hr in
theorem principalChartKernelMap_isIso : IsIso (principalChartKernelMap K j q hq) := by
  apply (isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf (S))).mp
  have h : IsIso ((SheafOfModules.toSheaf S.ringCatSheaf).map
      (principalChartKernelMap K j q hq)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_basicOpen (S))
    intro f
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (principalChartKernelMap_basicOpen_bijective K j q hq hr f)
  change IsIso ((sheafToPresheaf (Opens.grothendieckTopology
    (S)) AddCommGrpCat).map
      ((SheafOfModules.toSheaf S.ringCatSheaf).map (principalChartKernelMap K j q hq)))
  infer_instance

/-- Actual local trivialization of the original kernel on a proved principal affine chart. -/
def principalChartKernelIso : SheafOfModules.unit S.ringCatSheaf ≅ chartMarkedIdeal K j := by
  let := principalChartKernelMap_isIso K j q hq hr
  exact asIso (principalChartKernelMap K j q hq)

end PrincipalChart

end WP.Geometry.OriginalMarkedCartier
