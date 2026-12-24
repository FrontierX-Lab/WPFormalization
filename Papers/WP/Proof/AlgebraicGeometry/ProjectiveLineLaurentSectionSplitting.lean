import Papers.WP.Proof.AlgebraicGeometry.TwoOpenStructureSheafH1Lifting
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections

/-! Genuine Laurent section differences on the original projective line. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.AlgebraicGeometry.ProjectiveH1
open AffineH1

/-- A finite Laurent polynomial is an actual difference of the two polynomial parts. -/
theorem exists_laurent_difference {K : Type u} [CommRing K] (z : LaurentPolynomial K) :
    ∃ a b : Polynomial K, b.toLaurent - LaurentPolynomial.invert a.toLaurent = z := by
  induction z using LaurentPolynomial.induction_on' with
  | add z w hz hw =>
    obtain ⟨a, b, hab⟩ := hz
    obtain ⟨c, d, hcd⟩ := hw
    refine ⟨a + c, b + d, ?_⟩
    simp only [map_add]
    rw [show b.toLaurent + d.toLaurent -
        (LaurentPolynomial.invert a.toLaurent + LaurentPolynomial.invert c.toLaurent) =
        (b.toLaurent - LaurentPolynomial.invert a.toLaurent) +
          (d.toLaurent - LaurentPolynomial.invert c.toLaurent) by abel, hab, hcd]
  | C_mul_T n r =>
    by_cases hn : 0 ≤ n
    · refine ⟨0, Polynomial.monomial n.toNat r, ?_⟩
      simp only [map_zero, sub_zero, Polynomial.toLaurent_C_mul_T, Int.toNat_of_nonneg hn]
    · have hneg : 0 ≤ -n := le_of_lt (neg_pos.mpr (lt_of_not_ge hn))
      refine ⟨Polynomial.monomial (-n).toNat (-r), 0, ?_⟩
      simp only [map_zero, zero_sub, Polynomial.toLaurent_C_mul_T, map_mul,
        LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, Int.toNat_of_nonneg hneg,
        neg_neg, map_neg]

/-- The canonical original open-image evaluation is the genuine appLE map. -/
theorem imageSections_inv {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (IsOpenImmersion.ΓIsoTop f).inv = f.appLE f.opensRange ⊤
      (by rw [Scheme.Hom.preimage_opensRange]) := by
  simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Functor.mapIso_inv,
    Iso.op_inv, eqToIso.inv, eqToHom_op, Iso.symm_inv, Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE]

/-- Exact naturality of image sections along a smaller true open chart. -/
theorem imageSections_restrict {X Y Z : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    [IsOpenImmersion g] [IsOpenImmersion f]
    (h : (g ≫ f).opensRange ≤ f.opensRange) :
    Y.presheaf.map (homOfLE h).op ≫ (IsOpenImmersion.ΓIsoTop (g ≫ f)).inv =
      (IsOpenImmersion.ΓIsoTop f).inv ≫ g.appTop := by
  rw [imageSections_inv, imageSections_inv, Scheme.Hom.map_appLE]
  have hf : (⊤ : X.Opens) ≤ f ⁻¹ᵁ f.opensRange := by
    rw [Scheme.Hom.preimage_opensRange]
  have hg : g.appLE ⊤ ⊤ le_rfl = g.appTop := by
    change g.app ⊤ ≫ Z.presheaf.map (𝟙 (op (⊤ : Z.Opens))) = g.app ⊤
    exact (congrArg (fun k => g.app ⊤ ≫ k)
      (Z.presheaf.map_id (op (⊤ : Z.Opens)))).trans (Category.comp_id _)
  calc
    _ = f.appLE f.opensRange ⊤ hf ≫ g.appLE ⊤ ⊤ le_rfl :=
      (Scheme.Hom.appLE_comp_appLE g f f.opensRange ⊤ ⊤ hf le_rfl).symm
    _ = _ := congrArg (fun k => f.appLE f.opensRange ⊤ hf ≫ k) hg

def affineImageSectionsIso {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] : Γ(X, f.opensRange) ≅ R :=
  (IsOpenImmersion.ΓIsoTop f).symm ≪≫ Scheme.ΓSpecIso R

/-- Naturality keeps both actual affine-coordinate maps. -/
theorem affineImageSectionsIso_naturality {X : Scheme.{u}} {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (f : Spec R ⟶ X) [IsOpenImmersion f] [IsOpenImmersion (Spec.map φ)]
    (h : (Spec.map φ ≫ f).opensRange ≤ f.opensRange) :
    X.presheaf.map (homOfLE h).op ≫ (affineImageSectionsIso (Spec.map φ ≫ f)).hom =
      (affineImageSectionsIso f).hom ≫ φ := by
  dsimp only [affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, imageSections_restrict, Category.assoc,
    Scheme.ΓSpecIso_naturality, Category.assoc]

theorem affineImageSectionsIso_naturality_of_eq
    {X : Scheme.{u}} {R S : CommRingCat.{u}} (φ : R ⟶ S) (f : Spec R ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion (Spec.map φ)]
    (l : Spec S ⟶ X) [IsOpenImmersion l] (he : l = Spec.map φ ≫ f)
    (h : l.opensRange ≤ f.opensRange) :
    X.presheaf.map (homOfLE h).op ≫ (affineImageSectionsIso l).hom =
      (affineImageSectionsIso f).hom ≫ φ := by
  subst l
  exact affineImageSectionsIso_naturality φ f h

section Line
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
  WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
variable (K : Type u) [Field K]

def lineOverlap : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶ projectiveLine K :=
  Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K false)) ≫ linePolynomialChart K false

instance lineOverlap_open : IsOpenImmersion (lineOverlap K) := by
  dsimp only [lineOverlap]
  infer_instance

theorem lineOverlap_range : (lineOverlap K).opensRange =
    (linePolynomialChart K false).opensRange ⊓ (linePolynomialChart K true).opensRange := by
  have hp : linePolynomialChart K false ⁻¹ᵁ (linePolynomialChart K true).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) := by
    rw [linePolynomialChart_infinity_range]
    exact lineChart_preimage_infinityOpen K
  change (Spec.map _ ≫ linePolynomialChart K false).opensRange = _
  rw [Scheme.Hom.opensRange_comp, lineLaurentPolynomial_range, ← hp,
    Scheme.Hom.image_preimage_eq_opensRange_inf]

theorem lineOverlap_sections (b : Bool)
    (h : (lineOverlap K).opensRange ≤ (linePolynomialChart K b).opensRange) :
    (projectiveLine K).presheaf.map (homOfLE h).op ≫ (affineImageSectionsIso (lineOverlap K)).hom =
      (affineImageSectionsIso (linePolynomialChart K b)).hom ≫
        CommRingCat.ofHom (lineLaurentPolynomial K b) := by
  apply affineImageSectionsIso_naturality_of_eq _ _ _ _ h
  cases b
  · rfl
  · exact lineLaurent_square K

/-- A true chart-image section difference, with the actual two restriction maps. -/
theorem line_section_difference_on_open (W : (projectiveLine K).Opens)
    (hr : W = (lineOverlap K).opensRange)
    (h₀ : W ≤ (linePolynomialChart K false).opensRange)
    (h₁ : W ≤ (linePolynomialChart K true).opensRange) (c : Γ(projectiveLine K, W)) :
    ∃ a₀ : Γ(projectiveLine K, (linePolynomialChart K false).opensRange),
    ∃ a₁ : Γ(projectiveLine K, (linePolynomialChart K true).opensRange),
      (projectiveLine K).presheaf.map (homOfLE h₁).op a₁ -
        (projectiveLine K).presheaf.map (homOfLE h₀).op a₀ = c := by
  subst W
  let E := affineImageSectionsIso (lineOverlap K)
  obtain ⟨a, b, hab⟩ := exists_laurent_difference (E.hom c)
  let a₀ := (affineImageSectionsIso (linePolynomialChart K false)).inv a
  let a₁ := (affineImageSectionsIso (linePolynomialChart K true)).inv b
  refine ⟨a₀, a₁, ?_⟩
  have hn₀ := ConcreteCategory.congr_hom (lineOverlap_sections K false h₀) a₀
  have hn₁ := ConcreteCategory.congr_hom (lineOverlap_sections K true h₁) a₁
  change E.hom ((projectiveLine K).presheaf.map (homOfLE h₀).op a₀) =
    lineLaurentPolynomial K false ((affineImageSectionsIso (linePolynomialChart K false)).hom a₀)
    at hn₀
  change E.hom ((projectiveLine K).presheaf.map (homOfLE h₁).op a₁) =
    lineLaurentPolynomial K true ((affineImageSectionsIso (linePolynomialChart K true)).hom a₁)
    at hn₁
  dsimp only [a₀] at hn₀
  dsimp only [a₁] at hn₁
  rw [Iso.inv_hom_id_apply] at hn₀ hn₁
  apply E.commRingCatIsoToRingEquiv.injective
  change E.hom (_ - _) = E.hom c
  rw [map_sub, hn₀, hn₁, lineLaurent_negative, lineLaurent_positive]
  change b.toLaurent - LaurentPolynomial.invert a.toLaurent = E.hom c
  exact hab

/-- The original two-open difference is actually surjective. -/
theorem line_section_difference
    (c : Γ(projectiveLine K,
      (linePolynomialChart K false).opensRange ⊓ (linePolynomialChart K true).opensRange)) :
    ∃ a₀ : Γ(projectiveLine K, (linePolynomialChart K false).opensRange),
    ∃ a₁ : Γ(projectiveLine K, (linePolynomialChart K true).opensRange),
      (projectiveLine K).presheaf.map (homOfLE inf_le_right).op a₁ -
        (projectiveLine K).presheaf.map (homOfLE inf_le_left).op a₀ = c :=
  line_section_difference_on_open K _ (lineOverlap_range K).symm inf_le_left inf_le_right c

end Line

end WP.AlgebraicGeometry.ProjectiveH1
