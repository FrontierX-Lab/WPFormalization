import Papers.WP.Proof.Geometry.Node.GeneralFibreGeometricallyReduced

/-! Smooth source opens of the same arbitrary-field fibre and the two genuine
Laurent intersections of its infinity charts with the original Z-chart. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralFibreSmooth
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.GeneralFieldFibre WP.Geometry.ProjectiveSmoothing
  WP.Geometry.ProjectiveZeroFiber
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

def smoothOpen : (GeneralFieldFibre.Fibre K L ρ).Opens :=
  GeneralFieldFibre.chartOpen K L ρ 0 ⊔ GeneralFieldFibre.chartOpen K L ρ 1

theorem polynomialChart_range_le (b : Bool) :
    (GeneralFieldFibre.polynomialChart K L ρ b).opensRange ≤ smoothOpen K L ρ := by
  rw [GeneralFieldFibre.polynomialChart_range]
  cases b
  · exact le_sup_left
  · exact le_sup_right

def chartToSmooth (b : Bool) : Spec (CommRingCat.of (Polynomial L)) ⟶ smoothOpen K L ρ :=
  IsOpenImmersion.lift (smoothOpen K L ρ).ι (GeneralFieldFibre.polynomialChart K L ρ b) (by
    rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι]
    exact polynomialChart_range_le K L ρ b)

@[reassoc] theorem chartToSmooth_fac (b : Bool) : chartToSmooth K L ρ b ≫
    (smoothOpen K L ρ).ι = GeneralFieldFibre.polynomialChart K L ρ b :=
  IsOpenImmersion.lift_fac _ _ _

scoped instance chartToSmooth_open (b : Bool) : IsOpenImmersion (chartToSmooth K L ρ b) := by
  have : IsOpenImmersion (chartToSmooth K L ρ b ≫ (smoothOpen K L ρ).ι) := by
    rw [chartToSmooth_fac]
    infer_instance
  exact IsOpenImmersion.of_comp _ (smoothOpen K L ρ).ι
open scoped WP.Geometry.GeneralFibreSmooth

theorem charts_cover_smoothOpen (x : smoothOpen K L ρ) :
    ∃ b y, chartToSmooth K L ρ b y = x := by
  have hx : x.val ∈ GeneralFieldFibre.chartOpen K L ρ 0 ∨
      x.val ∈ GeneralFieldFibre.chartOpen K L ρ 1 := x.property
  rcases hx with hx | hx
  · have hr : x.val ∈ (GeneralFieldFibre.polynomialChart K L ρ false).opensRange := by
      rw [GeneralFieldFibre.polynomialChart_range]
      exact hx
    obtain ⟨y, hy⟩ := hr
    refine ⟨false, y, ?_⟩
    apply Subtype.ext
    change (chartToSmooth K L ρ false ≫ (smoothOpen K L ρ).ι) y = x.val
    rw [chartToSmooth_fac]
    exact hy
  · have hr : x.val ∈ (GeneralFieldFibre.polynomialChart K L ρ true).opensRange := by
      rw [GeneralFieldFibre.polynomialChart_range]
      exact hx
    obtain ⟨y, hy⟩ := hr
    refine ⟨true, y, ?_⟩
    apply Subtype.ext
    change (chartToSmooth K L ρ true ≫ (smoothOpen K L ρ).ι) y = x.val
    rw [chartToSmooth_fac]
    exact hy

def smoothOpenCover : (smoothOpen K L ρ).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ => Spec (CommRingCat.of (Polynomial L)))
    (chartToSmooth K L ρ) (charts_cover_smoothOpen K L ρ) (by intro b; infer_instance)

theorem polynomialChart_relativeDimension_one (b : Bool) : SmoothOfRelativeDimension 1
    (GeneralFieldFibre.polynomialChart K L ρ b ≫ GeneralFieldFibre.structureMorphism K L ρ) := by
  rw [GeneralFieldFibre.polynomialChart_ground]
  exact ScalarFibreGeometry.polynomialGround_relativeDimension_one L

theorem smoothOpen_relativeDimension_one : SmoothOfRelativeDimension 1
    ((smoothOpen K L ρ).ι ≫ GeneralFieldFibre.structureMorphism K L ρ) := by
  let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 1)
    (f := (smoothOpen K L ρ).ι ≫ GeneralFieldFibre.structureMorphism K L ρ)
      (𝒰 := smoothOpenCover K L ρ)).mpr
  intro b
  change Bool at b
  change SmoothOfRelativeDimension 1 (chartToSmooth K L ρ b ≫
    (smoothOpen K L ρ).ι ≫ GeneralFieldFibre.structureMorphism K L ρ)
  rw [chartToSmooth_fac_assoc]
  exact polynomialChart_relativeDimension_one K L ρ b

def laurentToPolynomial : Spec (CommRingCat.of (LaurentPolynomial L)) ⟶
    Spec (CommRingCat.of (Polynomial L)) := Spec.map (CommRingCat.ofHom Polynomial.toLaurent)

scoped instance laurentToPolynomial_open : IsOpenImmersion (laurentToPolynomial L) :=
  IsOpenImmersion.of_isLocalization (X : Polynomial L)
open scoped WP.Geometry.GeneralFibreSmooth

theorem laurentToPolynomial_range : (laurentToPolynomial L).opensRange =
    PrimeSpectrum.basicOpen (X : Polynomial L) := by
  rw [SetLike.ext'_iff]
  exact PrimeSpectrum.localization_away_comap_range (LaurentPolynomial L) X

theorem polynomialChart_preimage_z (b : Bool) :
    GeneralFieldFibre.polynomialChart K L ρ b ⁻¹ᵁ GeneralFieldFibre.chartOpen K L ρ 2 =
      PrimeSpectrum.basicOpen (X : Polynomial L) := by
  have hz : GeneralFieldFibre.scalarCoordinates K L ρ b 2 = X := by
    cases b <;> rfl
  exact (GeneralFieldFibre.polynomialChart_preimage_standard K L ρ b 2).trans
    (congrArg PrimeSpectrum.basicOpen hz)

def laurentChart (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial L)) ⟶
    GeneralFieldFibre.Fibre K L ρ := laurentToPolynomial L ≫ GeneralFieldFibre.polynomialChart K L ρ b

scoped instance laurentChart_open (b : Bool) : IsOpenImmersion (laurentChart K L ρ b) := by
  dsimp only [laurentChart]
  infer_instance
open scoped WP.Geometry.GeneralFibreSmooth

@[reassoc] theorem laurentChart_ground (b : Bool) : laurentChart K L ρ b ≫
    GeneralFieldFibre.structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (LaurentPolynomial L))) := by
  rw [laurentChart, Category.assoc, GeneralFieldFibre.polynomialChart_ground,
    laurentToPolynomial, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact Polynomial.toLaurent_C a

@[reassoc] theorem laurentChart_total (b : Bool) : laurentChart K L ρ b ≫
    GeneralFieldFibre.toTotal K L ρ = laurentToPolynomial L ≫
      Spec.map (CommRingCat.ofHom (GeneralFieldFibre.coefficientEvaluation K L ρ)) ≫
        ProjectiveZeroFiber.familyInfinityEmbedding K b := by
  rw [laurentChart, Category.assoc, GeneralFieldFibre.polynomialChart_total]

@[reassoc] theorem laurentChart_K (b : Bool) : laurentChart K L ρ b ≫
    GeneralFieldFibre.toTotal K L ρ ≫ ProjectiveSmoothing.groundMorphism K =
      Spec.map (CommRingCat.ofHom ((algebraMap L (LaurentPolynomial L)).comp
        (GeneralFieldFibre.groundMap K L ρ))) := by
  rw [GeneralFieldFibre.ground_square, laurentChart_ground_assoc, ← Spec.map_comp]
  rfl

theorem laurentChart_range (b : Bool) : (laurentChart K L ρ b).opensRange =
    GeneralFieldFibre.infinityOpen K L ρ b ⊓ GeneralFieldFibre.chartOpen K L ρ 2 := by
  change (laurentToPolynomial L ≫ GeneralFieldFibre.polynomialChart K L ρ b).opensRange = _
  rw [Scheme.Hom.opensRange_comp, laurentToPolynomial_range,
    ← polynomialChart_preimage_z K L ρ b, Scheme.Hom.image_preimage_eq_opensRange_inf,
    GeneralFieldFibre.polynomialChart_range]

theorem zToFibre_range : (GeneralFieldFibre.zToFibre K L ρ).opensRange =
    GeneralFieldFibre.chartOpen K L ρ 2 := by
  change (pullback.fst (GeneralFieldFibre.toTotal K L ρ)
    (ProjectiveZeroFiber.familyZEmbedding K)).opensRange = _
  rw [Scheme.Hom.opensRange_pullbackFst, ProjectiveZeroFiber.familyZEmbedding_range]
  rfl

def laurentToZ (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial L)) ⟶
    GeneralFieldFibre.ZChart K L ρ :=
  IsOpenImmersion.lift (GeneralFieldFibre.zToFibre K L ρ) (laurentChart K L ρ b) (by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, zToFibre_range, laurentChart_range]
    exact inf_le_right)

@[reassoc] theorem laurentToZ_fac (b : Bool) : laurentToZ K L ρ b ≫
    GeneralFieldFibre.zToFibre K L ρ = laurentChart K L ρ b := IsOpenImmersion.lift_fac _ _ _

theorem laurentIntersection_isPullback (b : Bool) : IsPullback (laurentToPolynomial L)
    (laurentToZ K L ρ b) (GeneralFieldFibre.polynomialChart K L ρ b)
      (GeneralFieldFibre.zToFibre K L ρ) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _
    (by rw [laurentToZ_fac]; rfl)
  rw [zToFibre_range, polynomialChart_preimage_z, laurentToPolynomial_range]

def laurentIntersectionIso (b : Bool) :
    pullback (GeneralFieldFibre.polynomialChart K L ρ b) (GeneralFieldFibre.zToFibre K L ρ) ≅
      Spec (CommRingCat.of (LaurentPolynomial L)) := (laurentIntersection_isPullback K L ρ b).isoPullback.symm

@[reassoc] theorem laurentIntersectionIso_inv_fst (b : Bool) : (laurentIntersectionIso K L ρ b).inv ≫
    pullback.fst (GeneralFieldFibre.polynomialChart K L ρ b) (GeneralFieldFibre.zToFibre K L ρ) =
      laurentToPolynomial L := (laurentIntersection_isPullback K L ρ b).isoPullback_hom_fst
@[reassoc] theorem laurentIntersectionIso_inv_snd (b : Bool) : (laurentIntersectionIso K L ρ b).inv ≫
    pullback.snd (GeneralFieldFibre.polynomialChart K L ρ b) (GeneralFieldFibre.zToFibre K L ρ) =
      laurentToZ K L ρ b := (laurentIntersection_isPullback K L ρ b).isoPullback_hom_snd

@[reassoc] theorem laurentToZ_ground (b : Bool) : laurentToZ K L ρ b ≫
    GeneralFieldFibre.zToFibre K L ρ ≫ GeneralFieldFibre.structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (LaurentPolynomial L))) := by
  rw [laurentToZ_fac_assoc, laurentChart_ground]

@[reassoc] theorem laurentToZ_total (b : Bool) : laurentToZ K L ρ b ≫
    GeneralFieldFibre.zToPlane K L ρ ≫ ProjectiveZeroFiber.familyZEmbedding K =
      laurentChart K L ρ b ≫ GeneralFieldFibre.toTotal K L ρ := by
  rw [← GeneralFieldFibre.zChart_square, laurentToZ_fac_assoc]

theorem laurentChart_relativeDimension_one (b : Bool) : SmoothOfRelativeDimension 1
    (laurentChart K L ρ b ≫ GeneralFieldFibre.structureMorphism K L ρ) := by
  have h := HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1)
    (laurentToPolynomial L) _ (polynomialChart_relativeDimension_one K L ρ b)
  exact h

theorem quotientChart_preimage_laurentRange (b : Bool) :
    GeneralFieldFibre.quotientChart K L ρ ⁻¹ᵁ (laurentChart K L ρ b).opensRange =
      PrimeSpectrum.basicOpen (GeneralFieldFibre.quotientCoordinates K L ρ
        (ProjectiveNodeComponents.activeIndex b)) := by
  rw [laurentChart_range, Scheme.Hom.preimage_inf]
  change GeneralFieldFibre.quotientChart K L ρ ⁻¹ᵁ GeneralFieldFibre.chartOpen K L ρ
    (ProjectiveNodeComponents.activeIndex b) ⊓
      GeneralFieldFibre.quotientChart K L ρ ⁻¹ᵁ GeneralFieldFibre.chartOpen K L ρ 2 = _
  rw [GeneralFieldFibre.quotientChart_preimage_standard,
    GeneralFieldFibre.quotientChart_preimage_standard]
  have hz : GeneralFieldFibre.quotientCoordinates K L ρ 2 = 1 := rfl
  rw [hz, PrimeSpectrum.basicOpen_one, inf_top_eq]


end WP.Geometry.GeneralFibreSmooth
