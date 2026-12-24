import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalUnitSectionPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealFrameBaseChange

/-! Normalize the actual two projective coordinates at the first two marks
while retaining the genuine generator at the third mark. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))

private def scalar (r : R) : unit X ⟶ unit X :=
  (actualGlobalUnitSectionEquiv (unit X)).symm (constants q r)

private theorem scalar_coefficient (r : R) : unitCoefficient (scalar q r) = constants q r :=
  (actualGlobalUnitSectionEquiv (unit X)).apply_symm_apply _

private theorem scalar_hom_ext {a b : unit X ⟶ unit X}
    (h : unitCoefficient a = unitCoefficient b) : a = b :=
  (actualGlobalUnitSectionEquiv (unit X)).injective h

private def scalarIso (r : Rˣ) : unit X ≅ unit X where
  hom := scalar q r
  inv := scalar q ↑r⁻¹
  hom_inv_id := by
    apply scalar_hom_ext
    rw [unitCoefficient_comp, scalar_coefficient, scalar_coefficient, ← map_mul]
    simp only [Units.mul_inv, map_one]
    rfl
  inv_hom_id := by
    apply scalar_hom_ext
    rw [unitCoefficient_comp, scalar_coefficient, scalar_coefficient, ← map_mul]
    simp only [Units.inv_mul, map_one]
    rfl

private abbrev P (f : Y ⟶ X) := Scheme.Modules.pullback f
private abbrev E (f : Y ⟶ X) := unitPullbackIso f

private theorem scalar_pullback (f : Y ⟶ X) (r : R) :
    (E f).inv ≫ (P f).map (scalar q r) ≫ (E f).hom = scalar (f ≫ q) r := by
  apply scalar_hom_ext
  rw [unitCoefficient_pullback, scalar_coefficient, scalar_coefficient]
  exact ConcreteCategory.congr_hom (constants_naturality f q) r

/-- The original unit-source section after pullback along an actual mark. -/
def actualMarkedLinePullSection (f : Y ⟶ X) {M : X.Modules} (t : unit X ⟶ M) :
    unit Y ⟶ (P f).obj M := (E f).inv ≫ (P f).map t

local notation "pull" => actualMarkedLinePullSection

private theorem pull_scalar (f : Y ⟶ X) {M : X.Modules} (t : unit X ⟶ M) (r : R) :
    pull f (scalar q r ≫ t) = scalar (f ≫ q) r ≫ pull f t := by
  rw [← scalar_pullback q f r]
  simp only [actualMarkedLinePullSection, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

private theorem pull_sub (f : Y ⟶ X) {M : X.Modules} (a b : unit X ⟶ M) :
    pull f (a - b) = pull f a - pull f b := by
  simp only [actualMarkedLinePullSection, Functor.map_sub, Preadditive.comp_sub]

variable {M : X.Modules} (t₀ : unit X ⟶ M) (s : Spec (CommRingCat.of R) ⟶ X)

/-- The true affine coefficient of another section in the frame supplied
by the original denominator at this mark. -/
def actualMarkedLineRatio [IsIso (pull s t₀)] (t : unit X ⟶ M) : R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom (unitCoefficient (pull s t ≫ inv (pull s t₀)))

private theorem ratio_self [IsIso (pull s t₀)] : actualMarkedLineRatio t₀ s t₀ = 1 := by
  rw [actualMarkedLineRatio, IsIso.hom_inv_id]
  exact map_one _

private theorem ratio_sub [IsIso (pull s t₀)] (a b : unit X ⟶ M) :
    actualMarkedLineRatio t₀ s (a - b) =
      actualMarkedLineRatio t₀ s a - actualMarkedLineRatio t₀ s b := by
  simp only [actualMarkedLineRatio, pull_sub, Preadditive.sub_comp, ← map_sub]
  rfl

private theorem ratio_scalar (hs : s ≫ q = 𝟙 _) [IsIso (pull s t₀)] (r : R) (t : unit X ⟶ M) :
    actualMarkedLineRatio t₀ s (scalar q r ≫ t) = r * actualMarkedLineRatio t₀ s t := by
  simp only [actualMarkedLineRatio, pull_scalar, Category.assoc, unitCoefficient_comp,
    scalar_coefficient, map_mul, hs]
  have h : (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      (constants (𝟙 (Spec (CommRingCat.of R))) r) = r := by
    have h' : constants (𝟙 (Spec (CommRingCat.of R))) ≫
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom = 𝟙 _ := by
      simp [constants]
    exact ConcreteCategory.congr_hom h' r
  rw [h]

set_option maxHeartbeats 950000 in
-- The ratios and the infinity generator are read on the original three marks.
/-- When the two genuine finite mark ratios differ by a unit, one
adjustment fixes both finite ratios and keeps the
original generator at the remaining mark. -/
theorem exists_actualMarkedLineSection_normalized
    (s₀ s₁ s₂ : Spec (CommRingCat.of R) ⟶ X)
    (h₀ : s₀ ≫ q = 𝟙 _) (h₁ : s₁ ≫ q = 𝟙 _) (h₂ : s₂ ≫ q = 𝟙 _)
    [IsIso (pull s₀ t₀)] [IsIso (pull s₁ t₀)] (t₁ : unit X ⟶ M)
    (hZero : pull s₂ t₀ = 0) [IsIso (pull s₂ t₁)]
    (hUnit : IsUnit (actualMarkedLineRatio t₀ s₁ t₁ - actualMarkedLineRatio t₀ s₀ t₁)) :
    ∃ t : unit X ⟶ M,
      actualMarkedLineRatio t₀ s₀ t = 0 ∧ actualMarkedLineRatio t₀ s₁ t = 1 ∧
        IsIso (pull s₂ t) := by
  obtain ⟨r,hr⟩ := hUnit
  let a := actualMarkedLineRatio t₀ s₀ t₁
  let u : unit X ⟶ M := scalar q ↑r⁻¹ ≫ (t₁ - scalar q a ≫ t₀)
  refine ⟨u,?_,?_,?_⟩
  · dsimp only [u]
    rw [ratio_scalar q t₀ s₀ h₀, ratio_sub, ratio_scalar q t₀ s₀ h₀, ratio_self, mul_one]
    change (↑r⁻¹ : R) * (a - a) = 0
    rw [sub_self, mul_zero]
  · dsimp only [u]
    rw [ratio_scalar q t₀ s₁ h₁, ratio_sub, ratio_scalar q t₀ s₁ h₁, ratio_self, mul_one]
    exact (congrArg (fun x : R => ↑r⁻¹ * x) hr.symm).trans (Units.inv_mul r)
  · dsimp only [u]
    rw [pull_scalar q s₂, pull_sub, pull_scalar q s₂, hZero, comp_zero, sub_zero, h₂]
    change IsIso ((scalarIso (𝟙 (Spec (CommRingCat.of R))) r⁻¹).hom ≫ pull s₂ t₁)
    infer_instance

private theorem scalar_affineBaseChange {K : Type} [CommRing K] [Algebra R K]
    (p : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X)
    (h : f ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))) (r : R) :
    scalar (f ≫ q) r = scalar p (algebraMap R K r) := by
  apply scalar_hom_ext
  rw [scalar_coefficient, scalar_coefficient]
  have hc : constants (f ≫ q) = CommRingCat.ofHom (algebraMap R K) ≫ constants p := by
    rw [h, constants, constants, Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact ConcreteCategory.congr_hom hc r

set_option maxHeartbeats 1400000 in
-- Normalizing the original lift with residues 0 and 1 leaves its actual pulled section intact.
/-- Normalizing the two marked ratios preserves the whole original
base-changed section when those ratios already become 0 and 1. -/
theorem exists_actualMarkedLineSection_normalized_preserving_baseChange
    {K : Type} [CommRing K] [Algebra R K]
    (p : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X)
    (hf : f ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (s₀ s₁ s₂ : Spec (CommRingCat.of R) ⟶ X)
    (h₀ : s₀ ≫ q = 𝟙 _) (h₁ : s₁ ≫ q = 𝟙 _) (h₂ : s₂ ≫ q = 𝟙 _)
    [IsIso (pull s₀ t₀)] [IsIso (pull s₁ t₀)] (t₁ : unit X ⟶ M)
    (hZero : pull s₂ t₀ = 0) [IsIso (pull s₂ t₁)]
    (hUnit : IsUnit (actualMarkedLineRatio t₀ s₁ t₁ - actualMarkedLineRatio t₀ s₀ t₁))
    (hRes₀ : algebraMap R K (actualMarkedLineRatio t₀ s₀ t₁) = 0)
    (hRes₁ : algebraMap R K (actualMarkedLineRatio t₀ s₁ t₁) = 1) :
    ∃ t : unit X ⟶ M,
      actualMarkedLineRatio t₀ s₀ t = 0 ∧ actualMarkedLineRatio t₀ s₁ t = 1 ∧
        IsIso (pull s₂ t) ∧ pull f t = pull f t₁ := by
  obtain ⟨r,hr⟩ := hUnit
  let a := actualMarkedLineRatio t₀ s₀ t₁
  let u : unit X ⟶ M := scalar q ↑r⁻¹ ≫ (t₁ - scalar q a ≫ t₀)
  refine ⟨u,?_,?_,?_,?_⟩
  · dsimp only [u]
    rw [ratio_scalar q t₀ s₀ h₀, ratio_sub, ratio_scalar q t₀ s₀ h₀, ratio_self, mul_one]
    change (↑r⁻¹ : R) * (a - a) = 0
    rw [sub_self, mul_zero]
  · dsimp only [u]
    rw [ratio_scalar q t₀ s₁ h₁, ratio_sub, ratio_scalar q t₀ s₁ h₁, ratio_self, mul_one]
    exact (congrArg (fun x : R => ↑r⁻¹ * x) hr.symm).trans (Units.inv_mul r)
  · dsimp only [u]
    rw [pull_scalar q s₂, pull_sub, pull_scalar q s₂, hZero, comp_zero, sub_zero, h₂]
    change IsIso ((scalarIso (𝟙 (Spec (CommRingCat.of R))) r⁻¹).hom ≫ pull s₂ t₁)
    infer_instance
  · have hr₁ : algebraMap R K (r : R) = 1 := by
      rw [hr, map_sub, hRes₁, hRes₀, sub_zero]
    have hri : algebraMap R K (↑r⁻¹ : R) = 1 := by
      have he := congrArg (algebraMap R K) (Units.inv_mul r)
      rw [map_mul, hr₁, mul_one, map_one] at he
      exact he
    have hZ : scalar p 0 = 0 := by
      apply scalar_hom_ext
      rw [scalar_coefficient, map_zero]
      rfl
    have hI : scalar p 1 = 𝟙 _ := by
      apply scalar_hom_ext
      rw [scalar_coefficient, map_one]
      rfl
    change pull f (scalar q ↑r⁻¹ ≫ (t₁ - scalar q a ≫ t₀)) = _
    rw [pull_scalar q f, pull_sub, pull_scalar q f, scalar_affineBaseChange q p f hf,
      scalar_affineBaseChange q p f hf, hri, show algebraMap R K a = 0 from hRes₀,
      hZ, hI, zero_comp, sub_zero, Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves
