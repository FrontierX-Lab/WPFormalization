import Papers.WP.Proof.Geometry.Node.ScalarPolynomialCharts

/-! The original nonzero categorical fibre is covered by its two true infinity
charts. Its Z-chart is their genuine scheme-theoretic intersection. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.NonzeroProjectiveLine
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing
  WP.Geometry.ProjectiveScalarFibre WP.Geometry.NonzeroProjectiveLine
variable (K : Type*) [Field K] (c : K) (hc : c ≠ 0)

theorem basicOpen_of_unit {R : Type*} [CommRing R] {a : R} (h : IsUnit a) :
    PrimeSpectrum.basicOpen a = ⊤ := by
  apply top_unique
  intro p _ hp
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hp h)

def laurentChart : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
    ProjectiveScalarFibre.Fibre K c :=
  (ProjectiveScalarFibre.zChartLaurentIso K c hc).inv ≫ ProjectiveScalarFibre.zToFibre K c

scoped instance laurentChart_open : IsOpenImmersion (laurentChart K c hc) := by
  dsimp only [laurentChart, ProjectiveScalarFibre.zToFibre]
  infer_instance
open scoped WP.Geometry.NonzeroProjectiveLine

@[reassoc] theorem laurentChart_total : laurentChart K c hc ≫
    ProjectiveScalarFibre.toTotal K c =
      Spec.map (CommRingCat.ofHom (NodeFibreAt.planeLaurentHom K c hc).toRingHom) ≫
        ProjectiveZeroFiber.familyZEmbedding K := by
  rw [laurentChart, Category.assoc, ProjectiveScalarFibre.zChart_square,
    ← Category.assoc, ProjectiveScalarFibre.zChartLaurentIso_inv_plane]

@[reassoc] theorem laurentChart_ground : laurentChart K c hc ≫
    ProjectiveScalarFibre.structureMorphism K c =
      Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))) :=
  ProjectiveScalarFibre.zChartLaurentIso_inv_ground K c hc

theorem laurentChart_range : (laurentChart K c hc).opensRange =
    ProjectiveScalarFibre.chartOpen K c 2 := by
  letI : IsOpenImmersion (ProjectiveScalarFibre.zToFibre K c) := by
    dsimp only [ProjectiveScalarFibre.zToFibre]; infer_instance
  change ((ProjectiveScalarFibre.zChartLaurentIso K c hc).inv ≫
    ProjectiveScalarFibre.zToFibre K c).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact ProjectiveScalarFibre.chartMap_range K c 2

def laurentCoordinates : Fin 3 → LaurentPolynomial K :=
  ![LaurentPolynomial.T 1, LaurentPolynomial.C c * LaurentPolynomial.T (-1), 1]

theorem laurentChart_preimage_standard (i : Fin 3) : laurentChart K c hc ⁻¹ᵁ
    ProjectiveScalarFibre.chartOpen K c i = PrimeSpectrum.basicOpen (laurentCoordinates K c i) := by
  rw [ProjectiveScalarFibre.chartOpen, ← Scheme.Hom.comp_preimage, laurentChart_total]
  erw [Scheme.Hom.comp_preimage, ProjectiveMarkedSmoothing.zEmbedding_preimage_chart,
    SpecMap_preimage_basicOpen]
  congr 1
  fin_cases i <;> simp [laurentCoordinates]

include hc in
theorem z_le_infinity (b : Bool) : ProjectiveScalarFibre.chartOpen K c 2 ≤
    ProjectiveScalarFibre.infinityOpen K c b := by
  rw [← laurentChart_range K c hc]
  intro p hp
  obtain ⟨q, rfl⟩ := hp
  change q ∈ laurentChart K c hc ⁻¹ᵁ ProjectiveScalarFibre.chartOpen K c
    (ProjectiveNodeComponents.activeIndex b)
  rw [laurentChart_preimage_standard]
  have hu : IsUnit (LaurentPolynomial.C c : LaurentPolynomial K) :=
    (isUnit_iff_ne_zero.mpr hc).map LaurentPolynomial.C
  cases b
  · rw [show laurentCoordinates K c (ProjectiveNodeComponents.activeIndex false) =
      LaurentPolynomial.T 1 from rfl, basicOpen_of_unit (LaurentPolynomial.isUnit_T 1)]
    trivial
  · rw [show laurentCoordinates K c (ProjectiveNodeComponents.activeIndex true) =
      LaurentPolynomial.C c * LaurentPolynomial.T (-1) from rfl,
      basicOpen_of_unit (hu.mul (LaurentPolynomial.isUnit_T (-1)))]
    trivial

theorem polynomialChart_preimage_z (b : Bool) : polynomialChart K c b ⁻¹ᵁ
    ProjectiveScalarFibre.chartOpen K c 2 = PrimeSpectrum.basicOpen (X : Polynomial K) := by
  rw [polynomialChart_preimage_standard]
  cases b <;> rfl

include hc in
theorem polynomialChart_preimage_other (b : Bool) : polynomialChart K c b ⁻¹ᵁ
    ProjectiveScalarFibre.infinityOpen K c (!b) =
      PrimeSpectrum.basicOpen (X : Polynomial K) := by
  change polynomialChart K c b ⁻¹ᵁ ProjectiveScalarFibre.chartOpen K c
    (ProjectiveNodeComponents.activeIndex (!b)) = _
  rw [polynomialChart_preimage_standard]
  have hu : IsUnit (C c : Polynomial K) :=
    (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
  cases b <;> change PrimeSpectrum.basicOpen (C c * X ^ 2 : Polynomial K) = _ <;>
    rw [PrimeSpectrum.basicOpen_mul, basicOpen_of_unit hu, top_inf_eq,
      PrimeSpectrum.basicOpen_pow _ 2 (by decide)]

include hc in
theorem infinity_inf : ProjectiveScalarFibre.infinityOpen K c false ⊓
    ProjectiveScalarFibre.infinityOpen K c true = ProjectiveScalarFibre.chartOpen K c 2 := by
  rw [← polynomialChart_range K c false,
    ← Scheme.Hom.image_preimage_eq_opensRange_inf,
    show polynomialChart K c false ⁻¹ᵁ ProjectiveScalarFibre.infinityOpen K c true =
      polynomialChart K c false ⁻¹ᵁ ProjectiveScalarFibre.chartOpen K c 2 by
        exact (polynomialChart_preimage_other K c hc false).trans
          (polynomialChart_preimage_z K c false).symm,
    Scheme.Hom.image_preimage_eq_opensRange_inf, polynomialChart_range]
  exact inf_eq_right.mpr (z_le_infinity K c hc false)

include hc in
theorem twoCharts_cover : ProjectiveScalarFibre.infinityOpen K c false ⊔
    ProjectiveScalarFibre.infinityOpen K c true = ⊤ := by
  apply top_unique
  rw [← ProjectiveScalarFibre.chartOpens_cover K c]
  apply iSup_le
  intro i
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right
  · exact (z_le_infinity K c hc false).trans le_sup_left

def twoChartCover : (ProjectiveScalarFibre.Fibre K c).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ => Spec (CommRingCat.of (Polynomial K)))
    (polynomialChart K c) (by
      intro x
      have h : x ∈ ProjectiveScalarFibre.infinityOpen K c false ⊔
          ProjectiveScalarFibre.infinityOpen K c true := by rw [twoCharts_cover K c hc]; trivial
      rcases h with h | h
      · rw [← polynomialChart_range] at h
        obtain ⟨y, hy⟩ := h
        exact ⟨false, y, hy⟩
      · rw [← polynomialChart_range] at h
        obtain ⟨y, hy⟩ := h
        exact ⟨true, y, hy⟩) (by intro b; infer_instance)

/-- The maps to the two actual polynomial charts are the unique lifts of the
fixed Laurent Z-chart, rather than arbitrary coordinate identifications. -/
def laurentToPolynomial (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
    Spec (CommRingCat.of (Polynomial K)) :=
  IsOpenImmersion.lift (polynomialChart K c b) (laurentChart K c hc) (by
    change (laurentChart K c hc).opensRange ≤ (polynomialChart K c b).opensRange
    rw [laurentChart_range, polynomialChart_range]
    exact z_le_infinity K c hc b)

@[reassoc] theorem laurentToPolynomial_chart (b : Bool) : laurentToPolynomial K c hc b ≫
    polynomialChart K c b = laurentChart K c hc := IsOpenImmersion.lift_fac _ _ _

scoped instance laurentToPolynomial_open (b : Bool) :
    IsOpenImmersion (laurentToPolynomial K c hc b) :=
by
  letI : IsOpenImmersion (laurentToPolynomial K c hc b ≫ polynomialChart K c b) := by
    rw [laurentToPolynomial_chart]
    infer_instance
  exact IsOpenImmersion.of_comp _ (polynomialChart K c b)

open scoped WP.Geometry.NonzeroProjectiveLine

theorem laurentToPolynomial_range (b : Bool) : (laurentToPolynomial K c hc b).opensRange =
    PrimeSpectrum.basicOpen (X : Polynomial K) := by
  have he : polynomialChart K c b ⁻¹ᵁ (laurentChart K c hc).opensRange =
      (laurentToPolynomial K c hc b).opensRange := by
    have h := Scheme.Hom.opensRange_comp (laurentToPolynomial K c hc b)
      (polynomialChart K c b)
    simpa only [laurentToPolynomial_chart, Scheme.Hom.preimage_image_eq] using
      congrArg (fun U => polynomialChart K c b ⁻¹ᵁ U) h
  rw [laurentChart_range, polynomialChart_preimage_z] at he
  exact he.symm

theorem laurentOverlap_isPullback : IsPullback (laurentToPolynomial K c hc true)
    (laurentToPolynomial K c hc false) (polynomialChart K c true) (polynomialChart K c false) := by
  apply IsOpenImmersion.isPullback
  · rw [laurentToPolynomial_chart, laurentToPolynomial_chart]
  · rw [polynomialChart_range, laurentToPolynomial_range]
    exact polynomialChart_preimage_other K c hc false

end WP.Geometry.NonzeroProjectiveLine
