import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFunctionalGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityLaurentMatching

/-! Polynomial sections of the original infinity line glue on the actual Laurent intersection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial LaurentPolynomial
open WP.Geometry.RelativeP1 WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing
open WP.Geometry.ModuleHomSheaf.LineFrame
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

private abbrev L := Line K R ρ
private abbrev A := Spec (CommRingCat.of (Polynomial R))
private abbrev W := Spec (CommRingCat.of (LaurentPolynomial R))
private abbrev j (b : Bool) : A R ⟶ L K R ρ := polynomialChart K R ρ b
private abbrev v (b : Bool) : W R ⟶ A R := overlapMorphism R b
private abbrev U (b : Bool) := (j K R ρ b) ''ᵁ ⊤
private abbrev w := v R false ≫ j K R ρ false
private abbrev V := (w K R ρ) ''ᵁ ⊤
private abbrev M := ideal (chartMark K R ρ true 0)
private abbrev d := inclusion (chartMark K R ρ true 0)

private theorem overlapOpen_eq_inf : V K R ρ = U K R ρ false ⊓ U K R ρ true := by
  simp only [V, w, U, Scheme.Hom.comp_image, Scheme.Hom.image_top_eq_opensRange,
    overlapMorphism_range, ← primary_preimage_infinity K R ρ,
    Scheme.Hom.image_preimage_eq_opensRange_inf]

private theorem overlapOpen_le (b : Bool) : V K R ρ ≤ U K R ρ b := by
  rw [overlapOpen_eq_inf]
  cases b
  · exact inf_le_left
  · exact inf_le_right

private theorem chartOpen_covers : ⨆ b, U K R ρ b = ⊤ := by
  simp only [U, Scheme.Hom.image_top_eq_opensRange]
  exact (twoChartCover K R ρ).iSup_opensRange

private abbrev polyOpen (b : Bool) : Γ(L K R ρ, U K R ρ b) ≅ CommRingCat.of (Polynomial R) :=
  ((j K R ρ b).appIso ⊤) ≪≫ Scheme.ΓSpecIso _

private abbrev laurOpen : Γ(L K R ρ, V K R ρ) ≅ CommRingCat.of (LaurentPolynomial R) :=
  ((w K R ρ).appIso ⊤) ≪≫ Scheme.ΓSpecIso _

private abbrev res (b : Bool) : Γ(L K R ρ, U K R ρ b) ⟶ Γ(L K R ρ, V K R ρ) :=
  (L K R ρ).presheaf.map (homOfLE (overlapOpen_le K R ρ b)).op

private theorem openImage_appIso_restrict_of_comp_eq {X Y Z : Scheme.{0}}
    (f : Y ⟶ X) [IsOpenImmersion f] (v : Z ⟶ Y) [IsOpenImmersion v]
    (w : Z ⟶ X) [IsOpenImmersion w] (he : v ≫ f = w) (h : w ''ᵁ ⊤ ≤ f ''ᵁ ⊤) :
    X.presheaf.map (homOfLE h).op ≫ (w.appIso ⊤).hom = (f.appIso ⊤).hom ≫ v.appTop := by
  subst w
  exact openImage_appIso_restrict f v h

private theorem res_polynomial (b : Bool) (p : Polynomial R) :
    (laurOpen K R ρ).hom (res K R ρ b ((polyOpen K R ρ b).inv p)) = overlapRingMap R b p := by
  have h (b : Bool) : v R b ≫ j K R ρ b = w K R ρ := by
    cases b
    · rfl
    · exact (overlap_square K R ρ).symm
  have hr := openImage_appIso_restrict_of_comp_eq (j K R ρ b) (v R b) (w K R ρ)
    (h b) (overlapOpen_le K R ρ b)
  have hΓ := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (overlapRingMap R b))
  have he : res K R ρ b ≫ (laurOpen K R ρ).hom =
      (polyOpen K R ρ b).hom ≫ CommRingCat.ofHom (overlapRingMap R b) := by
    change res K R ρ b ≫ ((w K R ρ).appIso ⊤).hom ≫
      (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))).hom = _
    rw [← Category.assoc, hr, Category.assoc]
    rw [show v R b = Spec.map (CommRingCat.ofHom (overlapRingMap R b)) from rfl,
      hΓ, ← Category.assoc]
    rfl
  exact ConcreteCategory.congr_hom he _ |>.trans (congrArg (overlapRingMap R b)
    (Iso.inv_hom_id_apply (polyOpen K R ρ b) p))

private theorem coefficient_injective (b : Bool)
    (a : unit (A R) ≅ (Scheme.Modules.pullback (j K R ρ b)).obj (M K R ρ)) :
    Function.Injective (fun s : HomSection (L K R ρ) (M K R ρ) (unit (L K R ρ)) (U K R ρ b) =>
      unitCoefficient (a.hom ≫ openImageUnitFunctionalEquiv (j K R ρ b) (M K R ρ) s)) := by
  intro s t h
  obtain ⟨q,_,hq⟩ := existsUnique_openImageUnitFunctional_coefficient (j K R ρ b) (M K R ρ) a _
  exact (hq s rfl).trans (hq t h.symm).symm

private theorem compatible_on_overlap {X : Scheme.{0}} {M N : X.Modules} {O₀ O₁ V : X.Opens}
    (hV : V = O₀ ⊓ O₁) (h₀ : V ≤ O₀) (h₁ : V ≤ O₁)
    (s₀ : HomSection X M N O₀) (s₁ : HomSection X M N O₁)
    (h : restrict X M N h₀ s₀ = restrict X M N h₁ s₁) :
    restrict X M N (inf_le_left : O₀ ⊓ O₁ ≤ O₀) s₀ =
      restrict X M N (inf_le_right : O₀ ⊓ O₁ ≤ O₁) s₁ := by
  subst V
  exact h

set_option maxHeartbeats 1400000 in
-- The proof restricts both actual local O-linear maps through the same open overlap.
/-- Every matching pair is realised by the actual infinity ideal functional on the original
projective family. -/
theorem exists_originalInfinityFunctional_of_laurent_matching
    (a : ∀ b, unit (A R) ≅ (Scheme.Modules.pullback (j K R ρ b)).obj (M K R ρ))
    (h0 : infinityIdealFunctional_polynomial K R ρ false (a false) (d K R ρ) = 1)
    (h1 : infinityIdealFunctional_polynomial K R ρ true (a true) (d K R ρ) = X)
    (p : Bool → Polynomial R)
    (hp : (p true).toLaurent = T 1 * LaurentPolynomial.invert (p false).toLaurent) :
    ∃ g : M K R ρ ⟶ unit (L K R ρ),
      ∀ b, infinityIdealFunctional_polynomial K R ρ b (a b) g = p b := by
  let pp (b : Bool) := (polyOpen K R ρ b).inv (p b)
  let xx := (polyOpen K R ρ true).inv (X : Polynomial R)
  let inc (b : Bool) := (d K R ρ).over (U K R ρ b)
  have hCoeff (b : Bool) := existsUnique_openImageUnitFunctional_coefficient
    (j K R ρ b) (M K R ρ) (a b) ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv (p b))
  choose s hs _ using hCoeff
  dsimp only at hs
  have h0local : s false = pp false • inc false := by
    apply coefficient_injective K R ρ false (a false)
    dsimp only
    rw [hs, openImageUnitFunctional_coefficient_smul]
    dsimp only [inc]
    rw [openImageUnitFunctionalEquiv_over]
    apply (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).commRingCatIsoToRingEquiv.injective
    rw [map_mul]
    let P := Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))
    change P.hom (P.inv (p false)) = (polyOpen K R ρ false).hom (pp false) *
      infinityIdealFunctional_polynomial K R ρ false (a false) (d K R ρ)
    rw [h0, mul_one, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  have h1local : xx • s true = pp true • inc true := by
    apply coefficient_injective K R ρ true (a true)
    dsimp only
    rw [openImageUnitFunctional_coefficient_smul, openImageUnitFunctional_coefficient_smul,
      hs]
    dsimp only [inc]
    rw [openImageUnitFunctionalEquiv_over]
    apply (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).commRingCatIsoToRingEquiv.injective
    rw [map_mul, map_mul]
    let P := Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))
    change (polyOpen K R ρ true).hom xx * P.hom (P.inv (p true)) =
      (polyOpen K R ρ true).hom (pp true) *
        infinityIdealFunctional_polynomial K R ρ true (a true) (d K R ρ)
    rw [h1, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, mul_comm]
  have hPoly : res K R ρ true (pp true) = res K R ρ true xx * res K R ρ false (pp false) := by
    apply (laurOpen K R ρ).commRingCatIsoToRingEquiv.injective
    change (laurOpen K R ρ).hom (res K R ρ true (pp true)) =
      (laurOpen K R ρ).hom (res K R ρ true xx * res K R ρ false (pp false))
    rw [map_mul, res_polynomial, res_polynomial, res_polynomial, overlapRingMap_X, positive_overlap,
      negative_overlap, RingHom.comp_apply]
    simp only [positive_overlap]
    exact hp
  have hUnit : IsUnit (res K R ρ true xx) := by
    rw [← isUnit_map_iff (laurOpen K R ρ).commRingCatIsoToRingEquiv]
    change IsUnit ((laurOpen K R ρ).hom (res K R ρ true ((polyOpen K R ρ true).inv X)))
    rw [res_polynomial, overlapRingMap_X]
    exact (isUnit_T 1)
  let cut (b : Bool) := restrict (L K R ρ) (M K R ρ) (unit (L K R ρ))
    (overlapOpen_le K R ρ b)
  have hc (b : Bool) : cut b (inc b) = (d K R ρ).over (V K R ρ) :=
    restrict_over (L K R ρ) (d K R ρ) (overlapOpen_le K R ρ b)
  have hEq : cut false (s false) = cut true (s true) := by
    obtain ⟨u, hu⟩ := hUnit
    have ha := congrArg (cut false) h0local
    have hb := congrArg (cut true) h1local
    change cut false (s false) =
      restrict (L K R ρ) (M K R ρ) (unit (L K R ρ)) (overlapOpen_le K R ρ false)
        (pp false • inc false) at ha
    change restrict (L K R ρ) (M K R ρ) (unit (L K R ρ)) (overlapOpen_le K R ρ true)
      (xx • s true) = restrict (L K R ρ) (M K R ρ) (unit (L K R ρ))
        (overlapOpen_le K R ρ true) (pp true • inc true) at hb
    rw [restrict_smul] at ha
    rw [restrict_smul, restrict_smul] at hb
    change cut false (s false) = res K R ρ false (pp false) • cut false (inc false) at ha
    change res K R ρ true xx • cut true (s true) =
      res K R ρ true (pp true) • cut true (inc true) at hb
    rw [hPoly, mul_smul, hc true, ← hc false, ← ha, ← hu] at hb
    have he := congrArg (fun z => (↑u⁻¹ : Γ(L K R ρ, V K R ρ)) • z) hb
    simpa only [smul_smul, Units.inv_mul, one_smul] using he.symm
  have hcompat (b c : Bool) : restrict (L K R ρ) (M K R ρ) (unit (L K R ρ))
      (inf_le_left : U K R ρ b ⊓ U K R ρ c ≤ U K R ρ b) (s b) =
        restrict (L K R ρ) (M K R ρ) (unit (L K R ρ))
          (inf_le_right : U K R ρ b ⊓ U K R ρ c ≤ U K R ρ c) (s c) := by
    cases b <;> cases c
    · rfl
    · exact compatible_on_overlap (overlapOpen_eq_inf K R ρ) _ _ _ _ hEq
    · exact compatible_on_overlap ((overlapOpen_eq_inf K R ρ).trans (inf_comm _ _)) _ _ _ _ hEq.symm
    · rfl
  obtain ⟨g, hg⟩ := exists_globalHom (L K R ρ) (M K R ρ) (unit (L K R ρ)) _
    (chartOpen_covers K R ρ) s hcompat
  refine ⟨g, fun b => ?_⟩
  have hh := hs b
  rw [← hg b, openImageUnitFunctionalEquiv_over] at hh
  change (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom
    (unitCoefficient ((a b).hom ≫ pullUnitFunctional (j K R ρ b) g)) = _
  rw [hh, Iso.inv_hom_id_apply]

private theorem infinityFunctional_eq_of_polynomial_eq
    (a : ∀ b, unit (A R) ≅ (Scheme.Modules.pullback (j K R ρ b)).obj (M K R ρ))
    (g h : M K R ρ ⟶ unit (L K R ρ))
    (he : ∀ b, infinityIdealFunctional_polynomial K R ρ b (a b) g =
      infinityIdealFunctional_polynomial K R ρ b (a b) h) : g = h := by
  let X := L K R ρ
  let F := M K R ρ
  let E := globalHomEquiv X F (unit X)
  let H : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(homSheaf X F (unit X)).presheaf, (homSheaf X F (unit X)).isSheaf⟩
  apply E.symm.injective
  refine H.eq_of_locally_eq' (U K R ρ) ⊤ (fun _ => homOfLE le_top)
    (le_of_eq (chartOpen_covers K R ρ).symm) _ _ ?_
  intro b
  change restrict X F (unit X) le_top (g.over ⊤) =
    restrict X F (unit X) le_top (h.over ⊤)
  rw [restrict_over, restrict_over]
  apply coefficient_injective K R ρ b (a b)
  dsimp only
  rw [openImageUnitFunctionalEquiv_over, openImageUnitFunctionalEquiv_over]
  exact (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).commRingCatIsoToRingEquiv.injective
    (he b)

/-- The two polynomial coordinates of a degree-one section in the original charts. -/
def infinityDegreeOnePolynomial (c : R × R) (b : Bool) : Polynomial R :=
  match b with
  | false => Polynomial.C c.1 + Polynomial.C c.2 * X
  | true => Polynomial.C c.2 + Polynomial.C c.1 * X

private theorem degreeOnePair_matches (c : R × R) :
    (infinityDegreeOnePolynomial R c true).toLaurent =
      T 1 * LaurentPolynomial.invert (infinityDegreeOnePolynomial R c false).toLaurent := by
  simp only [infinityDegreeOnePolynomial, map_add, map_mul,
    toLaurent_C, toLaurent_X, invert_C, invert_T]
  have hT : T (1 : ℤ) * T (-1 : ℤ) = (1 : LaurentPolynomial R) := by
    rw [← LaurentPolynomial.T_add]
    simp
  calc
    _ = LaurentPolynomial.C c.2 * (T (1 : ℤ) * T (-1 : ℤ)) +
        LaurentPolynomial.C c.1 * T 1 := by rw [hT, mul_one]
    _ = _ := by ring

/-- The global sections of the genuine dual of the infinity ideal are the
actual two polynomial coefficients, over every coefficient ring. -/
theorem exists_originalInfinityFunctional_has_polynomial_pair :
    ∃ (a : ∀ b, unit (A R) ≅ (Scheme.Modules.pullback (j K R ρ b)).obj (M K R ρ)),
      infinityIdealFunctional_polynomial K R ρ false (a false) (d K R ρ) = 1 ∧
      infinityIdealFunctional_polynomial K R ρ true (a true) (d K R ρ) = X ∧
      (∀ g : M K R ρ ⟶ unit (L K R ρ), ∃! c : R × R, ∀ b,
        infinityIdealFunctional_polynomial K R ρ b (a b) g = infinityDegreeOnePolynomial R c b) ∧
      (∀ c : R × R, ∃! g : M K R ρ ⟶ unit (L K R ρ), ∀ b,
        infinityIdealFunctional_polynomial K R ρ b (a b) g =
          infinityDegreeOnePolynomial R c b) := by
  obtain ⟨a,h0,h1,ha⟩ := exists_originalInfinityFunctional_degreeOne_coordinates K R ρ
  refine ⟨a,h0,h1,?_,?_⟩
  · intro g
    obtain ⟨c,hc,hu⟩ := ha g
    refine ⟨c,?_,?_⟩
    · intro b
      cases b
      · exact hc.1
      · exact hc.2
    · intro c' hc'
      exact hu c' ⟨hc' false,hc' true⟩
  · intro c
    obtain ⟨g,hg⟩ := exists_originalInfinityFunctional_of_laurent_matching K R ρ a h0 h1
      (infinityDegreeOnePolynomial R c) (degreeOnePair_matches R c)
    exact ⟨g,hg,fun h hh => infinityFunctional_eq_of_polynomial_eq K R ρ a h g
      (fun b => (hh b).trans (hg b).symm)⟩

private theorem eq_identity_of_unitCoefficient_one {Y : Scheme.{0}}
    (e : unit Y ⟶ unit Y) (h : unitCoefficient e = 1) : e = 𝟙 _ := by
  ext V x
  rw [unitMapValue, h, map_one, mul_one]
  rfl

/-- The actual inclusion and the complementary global functional generate the
positive infinity line on the two original affine opens. -/
theorem exists_originalInfinityFunctional_unit_generators :
    ∃ g : M K R ρ ⟶ unit (L K R ρ),
      IsIso (pullUnitFunctional (j K R ρ false) (d K R ρ)) ∧
      IsIso (pullUnitFunctional (j K R ρ true) g) := by
  obtain ⟨a,_,_,_,h⟩ := exists_originalInfinityFunctional_has_polynomial_pair K R ρ
  obtain ⟨g,hg,_⟩ := h (0,1)
  refine ⟨g,?_,?_⟩
  · let : IsIso ((Scheme.Modules.pullback (j K R ρ false)).map (d K R ρ)) :=
      actualRelativeInfinity_finiteChart_isIso K R ρ
    unfold pullUnitFunctional
    infer_instance
  · have h1 : infinityIdealFunctional_polynomial K R ρ true (a true) g = 1 := by
      simpa only [infinityDegreeOnePolynomial, Prod.snd, Prod.fst, map_zero, map_one,
        zero_mul, add_zero] using hg true
    have hc : unitCoefficient ((a true).hom ≫ pullUnitFunctional (j K R ρ true) g) = 1 := by
      apply (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).commRingCatIsoToRingEquiv.injective
      change infinityIdealFunctional_polynomial K R ρ true (a true) g =
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom 1
      rw [map_one,h1]
    have he := eq_identity_of_unitCoefficient_one _ hc
    have hg' : pullUnitFunctional (j K R ρ true) g = (a true).inv :=
      (cancel_epi (a true).hom).mp (he.trans (a true).hom_inv_id.symm)
    rw [hg']
    infer_instance

private theorem overlap_inclusion_isIso : IsIso (pullUnitFunctional (w K R ρ) (d K R ρ)) := by
  let j₀ := j K R ρ false
  let v₀ := v R false
  let : IsIso ((Scheme.Modules.pullback j₀).map (d K R ρ)) :=
    actualRelativeInfinity_finiteChart_isIso K R ρ
  let : IsIso (pullUnitFunctional j₀ (d K R ρ)) := by
    unfold pullUnitFunctional
    infer_instance
  let : IsIso (pullUnitFunctional v₀ (pullUnitFunctional j₀ (d K R ρ))) := by
    unfold pullUnitFunctional
    infer_instance
  have he := pullUnitFunctional_comp j₀ v₀ (d K R ρ)
  let : IsIso ((Scheme.Modules.pullbackComp v₀ j₀).hom.app (M K R ρ) ≫
      pullUnitFunctional (w K R ρ) (d K R ρ)) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackComp v₀ j₀).hom.app (M K R ρ)) _

set_option maxHeartbeats 1500000 in
-- Both affine changes of rings are compared on the actual third Laurent scheme.
private theorem overlap_difference_on_image
    (z : HomSection (L K R ρ) (M K R ρ) (unit (L K R ρ)) (V K R ρ)) :
    ∃ s₀ : HomSection (L K R ρ) (M K R ρ) (unit (L K R ρ)) (U K R ρ false),
    ∃ s₁ : HomSection (L K R ρ) (M K R ρ) (unit (L K R ρ)) (U K R ρ true),
      restrict (L K R ρ) (M K R ρ) (unit (L K R ρ)) (overlapOpen_le K R ρ true) s₁ -
        restrict (L K R ρ) (M K R ρ) (unit (L K R ρ)) (overlapOpen_le K R ρ false) s₀ = z := by
  let X₀ := L K R ρ
  let F := M K R ρ
  let c := d K R ρ
  let θ := w K R ρ
  let E := openImageUnitFunctionalEquiv θ F
  let : IsIso (pullUnitFunctional θ c) := overlap_inclusion_isIso K R ρ
  let A₀ := (asIso (pullUnitFunctional θ c)).symm
  let r := (θ.appIso ⊤).inv (unitCoefficient (A₀.hom ≫ E z))
  have hz : z = r • c.over (V K R ρ) := by
    obtain ⟨s,_,hs⟩ := existsUnique_openImageUnitFunctional_coefficient θ F A₀
      (unitCoefficient (A₀.hom ≫ E z))
    apply (hs z rfl).trans (hs _ ?_).symm
    rw [openImageUnitFunctional_coefficient_smul, openImageUnitFunctionalEquiv_over]
    have h1 : A₀.hom ≫ pullUnitFunctional θ c = 𝟙 _ := (asIso _).inv_hom_id
    rw [h1]
    change (θ.appIso ⊤).hom r * 1 = _
    rw [mul_one, Iso.inv_hom_id_apply]
  obtain ⟨a,_,h1,_⟩ := exists_originalInfinityFunctional_degreeOne_coordinates K R ρ
  let xx := (polyOpen K R ρ true).inv (X : Polynomial R)
  obtain ⟨p,q,hpq⟩ := WP.AlgebraicGeometry.ProjectiveH1.exists_laurentDegreeOneDifference
    ((T 1 : LaurentPolynomial R) * (laurOpen K R ρ).hom r)
  let pp := (polyOpen K R ρ false).inv p
  let qq := (polyOpen K R ρ true).inv q
  obtain ⟨s,hs,_⟩ := existsUnique_openImageUnitFunctional_coefficient (j K R ρ true) F
    (a true) ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv q)
  have hloc : xx • s = qq • c.over (U K R ρ true) := by
    apply coefficient_injective K R ρ true (a true)
    dsimp only
    rw [openImageUnitFunctional_coefficient_smul, openImageUnitFunctional_coefficient_smul,
      hs, openImageUnitFunctionalEquiv_over]
    let P := Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))
    apply P.commRingCatIsoToRingEquiv.injective
    rw [map_mul,map_mul]
    change (polyOpen K R ρ true).hom xx * P.hom (P.inv q) =
      (polyOpen K R ρ true).hom qq * infinityIdealFunctional_polynomial K R ρ true (a true) c
    rw [h1, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, mul_comm]
  have hpoly : res K R ρ true qq - res K R ρ true xx * res K R ρ false pp =
      res K R ρ true xx * r := by
    apply (laurOpen K R ρ).commRingCatIsoToRingEquiv.injective
    change (laurOpen K R ρ).hom (res K R ρ true qq - res K R ρ true xx * res K R ρ false pp) =
      (laurOpen K R ρ).hom (res K R ρ true xx * r)
    rw [map_sub, map_mul, map_mul, res_polynomial, res_polynomial, res_polynomial,
      overlapRingMap_X, negative_overlap, RingHom.comp_apply]
    simp only [positive_overlap]
    exact hpq
  have hUnit : IsUnit (res K R ρ true xx) := by
    rw [← isUnit_map_iff (laurOpen K R ρ).commRingCatIsoToRingEquiv]
    change IsUnit ((laurOpen K R ρ).hom (res K R ρ true ((polyOpen K R ρ true).inv X)))
    rw [res_polynomial, overlapRingMap_X]
    exact isUnit_T 1
  let cut (b : Bool) := restrict X₀ F (unit X₀) (overlapOpen_le K R ρ b)
  refine ⟨pp • c.over (U K R ρ false),s,?_⟩
  change cut true s - cut false (pp • c.over (U K R ρ false)) = z
  obtain ⟨u,hu⟩ := hUnit
  have hcut := congrArg (cut true) hloc
  change restrict X₀ F (unit X₀) (overlapOpen_le K R ρ true) (xx • s) =
      restrict X₀ F (unit X₀) (overlapOpen_le K R ρ true) (qq • c.over (U K R ρ true)) at hcut
  rw [restrict_smul,restrict_smul,restrict_over] at hcut
  change res K R ρ true xx • cut true s = res K R ρ true qq • c.over (V K R ρ) at hcut
  have hf : cut false (pp • c.over (U K R ρ false)) =
      res K R ρ false pp • c.over (V K R ρ) := by
    dsimp only [cut]
    rw [restrict_smul, restrict_over]
  have he : res K R ρ true xx • (cut true s - cut false (pp • c.over (U K R ρ false))) =
      res K R ρ true xx • z := by
    rw [smul_sub, hcut, hf, ← mul_smul, ← sub_smul, hpoly, mul_smul, ← hz]
  rw [← hu] at he
  have hh := congrArg (fun b => (↑u⁻¹ : Γ(X₀, V K R ρ)) • b) he
  simpa only [smul_smul, Units.inv_mul, one_smul] using hh

private theorem imageOpen_difference_to_inf {Y : Scheme.{0}} {F G : Y.Modules}
    {U₀ U₁ V : Y.Opens} (hV : V = U₀ ⊓ U₁) (h₀ : V ≤ U₀) (h₁ : V ≤ U₁)
    (h : ∀ z : HomSection Y F G V, ∃ s₀ : HomSection Y F G U₀, ∃ s₁ : HomSection Y F G U₁,
      restrict Y F G h₁ s₁ - restrict Y F G h₀ s₀ = z)
    (z : HomSection Y F G (U₀ ⊓ U₁)) :
    ∃ s₀ : HomSection Y F G U₀, ∃ s₁ : HomSection Y F G U₁,
      restrict Y F G inf_le_right s₁ - restrict Y F G inf_le_left s₀ = z := by
  subst V
  exact h z

/-- The genuine two charts of the original positive infinity line have surjective
Čech difference after every change of the coefficient ring. -/
theorem originalInfinityFunctional_overlap_difference
    (z : HomSection (L K R ρ) (M K R ρ) (unit (L K R ρ))
      (U K R ρ false ⊓ U K R ρ true)) :
    ∃ s₀ : HomSection (L K R ρ) (M K R ρ) (unit (L K R ρ)) (U K R ρ false),
    ∃ s₁ : HomSection (L K R ρ) (M K R ρ) (unit (L K R ρ)) (U K R ρ true),
      restrict (L K R ρ) (M K R ρ) (unit (L K R ρ)) inf_le_right s₁ -
        restrict (L K R ρ) (M K R ρ) (unit (L K R ρ)) inf_le_left s₀ = z :=
  imageOpen_difference_to_inf (overlapOpen_eq_inf K R ρ) _ _
    (overlap_difference_on_image K R ρ) z

end WP.AlgebraicGeometry.MarkedCurves
