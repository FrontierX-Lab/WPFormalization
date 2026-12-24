import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityFiniteChartCoordinate

/-! The two finite normalized marks force the original third marked line
section to generate on the true infinity chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)
private abbrev L := Line K R ρ
private abbrev j (b : Bool) := polynomialChart K R ρ b
private abbrev Z := Spec (CommRingCat.of (Polynomial R))
private abbrev M := ideal (chartMark K R ρ true 0)
private abbrev D := homSheaf (L K R ρ) (M K R ρ) (unit (L K R ρ))
private abbrev d := inclusion (chartMark K R ρ true 0)
private abbrev t₀ : unit (L K R ρ) ⟶ D K R ρ := actualFunctionalUnitSection (d K R ρ)

private theorem coefficient_one_eq_identity {X : Scheme.{0}} (a : unit X ⟶ unit X)
    (h : unitCoefficient a = 1) : a = 𝟙 _ := by
  apply (actualGlobalUnitSectionEquiv (unit X)).injective
  exact h

private theorem affine_chart_dual_frame {A : Type} [CommRing A]
    {Y W : Scheme.{0}} {N : Y.Modules} (q : Y ⟶ Spec (CommRingCat.of A))
    (p : W ⟶ Spec (CommRingCat.of A)) (f : W ⟶ Y)
    (h : f ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap A A)))
    (a : unit W ≅ (Scheme.Modules.pullback f).obj N) (t : N ⟶ unit Y) :
    pull f (actualFunctionalUnitSection t) ≫ comparison f N (unit Y) ≫
        (homIso W a.symm (unitPullbackIso f)).hom ≫ (homUnitIso W (unit W)).hom =
      a.hom ≫ pullUnitFunctional f t := by
  calc
    _ = (pull f (actualFunctionalUnitSection t) ≫ comparison f N (unit Y) ≫
        (homIso W a.symm (unitPullbackIso f)).hom) ≫ (homUnitIso W (unit W)).hom := by
          simp only [Category.assoc]
    _ = _ := by
      rw [actualFunctionalUnitSection_pullback_transport q p f h t a.symm,
        actualFunctionalUnitSection_unit]
      rfl

set_option maxHeartbeats 1200000 in
-- The exact pulled dual frame is on each original affine chart.
private theorem actualRelativeInfinity_chartDualFrame_over_affine (b : Bool)
    (a : unit (Z R) ≅ (Scheme.Modules.pullback (j K R ρ b)).obj (M K R ρ))
    (g : M K R ρ ⟶ unit (L K R ρ)) :
    pull (j K R ρ b) (actualFunctionalUnitSection g) ≫
        comparison (j K R ρ b) (M K R ρ) (unit (L K R ρ)) ≫
        (homIso (Z R) a.symm (unitPullbackIso (j K R ρ b))).hom ≫
        (homUnitIso (Z R) (unit (Z R))).hom =
      a.hom ≫ pullUnitFunctional (j K R ρ b) g := by
  let q := toBase K R ρ
  let p := j K R ρ b ≫ q
  have hGround : j K R ρ b ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) := by
    have h : CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) := rfl
    simp only [h,Spec.map_id,Category.comp_id,p]
  exact affine_chart_dual_frame q p (j K R ρ b) hGround a g

private theorem model_mark_eval (r : R) (g : M K R ρ ⟶ unit (L K R ρ))
    [IsIso (pull (j K R ρ false) (t₀ K R ρ))]
    [hMark : IsIso (pull (chartMark K R ρ false r) (t₀ K R ρ))] :
    actualMarkedLineRatio (t₀ K R ρ) (chartMark K R ρ false r)
      (actualFunctionalUnitSection g) =
      Polynomial.eval r
        (actualMarkedLineRatio (t₀ K R ρ) (j K R ρ false) (actualFunctionalUnitSection g)) := by
  let c := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r))
  let : IsIso (pull (c ≫ j K R ρ false) (t₀ K R ρ)) := hMark
  change (Scheme.ΓSpecIso _).hom (unitCoefficient
    (pull (c ≫ j K R ρ false) (actualFunctionalUnitSection g) ≫
      inv (pull (c ≫ j K R ρ false) (t₀ K R ρ)))) = _
  rw [actualMarkedLinePullSection_ratio_comp]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Polynomial.evalRingHom r))) _

private theorem affine_ratio_in_frame {Y : Scheme.{0}} {N : Y.Modules}
    (q : Z R ⟶ Y) (s t : unit Y ⟶ N)
    (e : (Scheme.Modules.pullback q).obj N ≅ unit (Z R))
    (hs : pull q s ≫ e.hom = 𝟙 _)
    (a : unit (Z R) ⟶ unit (Z R)) (ht : pull q t ≫ e.hom = a) :
    ∃ _ : IsIso (pull q s), actualMarkedLineRatio s q t =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom (unitCoefficient a) := by
  let : IsIso (pull q s ≫ e.hom) := by rw [hs]; infer_instance
  let hIso : IsIso (pull q s) := IsIso.of_isIso_comp_right _ e.hom
  let : IsIso (pull q s) := hIso
  have he : inv (pull q s) = e.hom := by
    apply (cancel_epi (pull q s)).mp
    rw [IsIso.hom_inv_id, hs]
  exact ⟨hIso, by rw [actualMarkedLineRatio, he, ht]⟩

private abbrev frameType (b : Bool) :=
  unit (Z R) ≅ (Scheme.Modules.pullback (j K R ρ b)).obj (M K R ρ)

private abbrev coeff (b : Bool) (a : frameType K R ρ b) (g : M K R ρ ⟶ unit (L K R ρ)) :=
  infinityIdealFunctional_polynomial K R ρ b a g

private theorem framed_identity (b : Bool) (a : frameType K R ρ b)
    (g : M K R ρ ⟶ unit (L K R ρ)) (h : coeff K R ρ b a g = 1) :
    a.hom ≫ pullUnitFunctional (j K R ρ b) g = 𝟙 _ := by
  apply coefficient_one_eq_identity
  let I := Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))
  apply I.commRingCatIsoToRingEquiv.injective
  change coeff K R ρ b a g = I.hom 1
  rw [h, map_one]

private def frameIso (b : Bool)
    [IsIso (comparison (j K R ρ b) (M K R ρ) (unit (L K R ρ)))]
    (a : frameType K R ρ b) :
    (Scheme.Modules.pullback (j K R ρ b)).obj (D K R ρ) ≅ unit (Z R) :=
  asIso (comparison (j K R ρ b) (M K R ρ) (unit (L K R ρ))) ≪≫
    homIso (Z R) a.symm (unitPullbackIso (j K R ρ b)) ≪≫ homUnitIso (Z R) (unit (Z R))

private theorem frameIso_apply (b : Bool)
    [IsIso (comparison (j K R ρ b) (M K R ρ) (unit (L K R ρ)))]
    (a : frameType K R ρ b) (g : M K R ρ ⟶ unit (L K R ρ)) :
    pull (j K R ρ b) (actualFunctionalUnitSection g) ≫ (frameIso K R ρ b a).hom =
      a.hom ≫ pullUnitFunctional (j K R ρ b) g :=
  actualRelativeInfinity_chartDualFrame_over_affine K R ρ b a g

private theorem ratio_read [IsIso (comparison (j K R ρ false) (M K R ρ) (unit (L K R ρ)))]
    (a : frameType K R ρ false) (ha : coeff K R ρ false a (d K R ρ) = 1)
    (g : M K R ρ ⟶ unit (L K R ρ)) :
    ∃ _ : IsIso (pull (j K R ρ false) (t₀ K R ρ)),
      actualMarkedLineRatio (t₀ K R ρ) (j K R ρ false) (actualFunctionalUnitSection g) =
        coeff K R ρ false a g :=
  affine_ratio_in_frame R (j K R ρ false) (t₀ K R ρ) (actualFunctionalUnitSection g)
    (frameIso K R ρ false a)
    ((frameIso_apply K R ρ false a (d K R ρ)).trans (framed_identity K R ρ false a _ ha))
    (a.hom ≫ pullUnitFunctional (j K R ρ false) g) (frameIso_apply K R ρ false a g)

set_option maxHeartbeats 1600000 in
-- Literal polynomial coefficients are the actual evaluations in the pulled divisor frame.
private theorem finite_ratios_of_frame
    (hComp : IsIso (comparison (j K R ρ false) (M K R ρ) (unit (L K R ρ))))
    (a : unit (Z R) ≅ (Scheme.Modules.pullback (j K R ρ false)).obj (M K R ρ))
    (ha : infinityIdealFunctional_polynomial K R ρ false a (d K R ρ) = 1)
    (g : M K R ρ ⟶ unit (L K R ρ)) (r : R)
    [IsIso (pull (chartMark K R ρ false r) (t₀ K R ρ))] :
    actualMarkedLineRatio (t₀ K R ρ) (chartMark K R ρ false r) (actualFunctionalUnitSection g) =
      Polynomial.eval r (infinityIdealFunctional_polynomial K R ρ false a g) := by
  let : IsIso (comparison (j K R ρ false) (M K R ρ) (unit (L K R ρ))) := hComp
  obtain ⟨hIso, hRatio⟩ := ratio_read K R ρ a ha g
  let : IsIso (pull (j K R ρ false) (t₀ K R ρ)) := hIso
  exact (model_mark_eval K R ρ r g).trans (congrArg (Polynomial.eval r) hRatio)

private theorem normalized_polynomial (c : R × R)
    (h₀ : Polynomial.eval 0 (infinityDegreeOnePolynomial R c false) = 0)
    (h₁ : Polynomial.eval 1 (infinityDegreeOnePolynomial R c false) = 1) :
    infinityDegreeOnePolynomial R c true = 1 := by
  have hc₀ : c.1 = 0 := by simpa [infinityDegreeOnePolynomial] using h₀
  have hc₁ : c.2 = 1 := by simpa [infinityDegreeOnePolynomial, hc₀] using h₁
  simp [infinityDegreeOnePolynomial, hc₀, hc₁]

private theorem generates_of_coefficient_one (b : Bool)
    (hComp : IsIso (comparison (j K R ρ b) (M K R ρ) (unit (L K R ρ))))
    (a : frameType K R ρ b) (g : M K R ρ ⟶ unit (L K R ρ))
    (h : coeff K R ρ b a g = 1) :
    IsIso (pull (j K R ρ b) (actualFunctionalUnitSection g)) := by
  let : IsIso (comparison (j K R ρ b) (M K R ρ) (unit (L K R ρ))) := hComp
  let e := frameIso K R ρ b a
  have hid : pull (j K R ρ b) (actualFunctionalUnitSection g) ≫ e.hom = 𝟙 _ :=
    (frameIso_apply K R ρ b a g).trans (framed_identity K R ρ b a g h)
  let : IsIso (pull (j K R ρ b) (actualFunctionalUnitSection g) ≫ e.hom) := by
    rw [hid]
    infer_instance
  exact IsIso.of_isIso_comp_right _ e.hom

set_option maxHeartbeats 1100000 in
-- The whole section is chosen by the actual two-chart coefficient pair.
/-- All pairs of finite marked values are attained by whole original
Cartier line functionals over the arbitrary affine base. -/
theorem exists_actualRelativeInfinityFunctional_with_finiteRatios
    (hComp : IsIso (comparison (j K R ρ false) (M K R ρ) (unit (L K R ρ))))
    [IsIso (pull (chartMark K R ρ false 0) (t₀ K R ρ))]
    [IsIso (pull (chartMark K R ρ false 1) (t₀ K R ρ))]
    (r₀ r₁ : R) :
    ∃ g : M K R ρ ⟶ unit (L K R ρ),
      actualMarkedLineRatio (t₀ K R ρ) (chartMark K R ρ false 0)
        (actualFunctionalUnitSection g) = r₀ ∧
      actualMarkedLineRatio (t₀ K R ρ) (chartMark K R ρ false 1)
        (actualFunctionalUnitSection g) = r₁ := by
  obtain ⟨a,ha,_,_,hA⟩ := exists_originalInfinityFunctional_has_polynomial_pair K R ρ
  obtain ⟨g,hg,_⟩ := hA (r₀,r₁-r₀)
  refine ⟨g,?_,?_⟩ <;> rw [finite_ratios_of_frame K R ρ hComp (a false) ha, hg false]
  · simp [infinityDegreeOnePolynomial]
  · simp only [infinityDegreeOnePolynomial, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, mul_one]
    abel

set_option maxHeartbeats 1750000 in
-- The finite chart coefficient comes from the actual original whole functional.
/-- A genuinely normalized section of the original infinity divisor
generates on the whole original infinity chart over any affine base. -/
theorem actualRelativeInfinity_normalizedSection_generator
    (hComp : ∀ b, IsIso (comparison (j K R ρ b) (M K R ρ) (unit (L K R ρ))))
    (g : M K R ρ ⟶ unit (L K R ρ))
    [IsIso (pull (chartMark K R ρ false 0) (t₀ K R ρ))]
    [IsIso (pull (chartMark K R ρ false 1) (t₀ K R ρ))]
    (h₀ : actualMarkedLineRatio (t₀ K R ρ) (chartMark K R ρ false 0)
      (actualFunctionalUnitSection g) = 0)
    (h₁ : actualMarkedLineRatio (t₀ K R ρ) (chartMark K R ρ false 1)
      (actualFunctionalUnitSection g) = 1) :
    IsIso (pull (j K R ρ true) (actualFunctionalUnitSection g)) := by
  obtain ⟨a,ha,_,hAll,_⟩ := exists_originalInfinityFunctional_has_polynomial_pair K R ρ
  obtain ⟨c,hc,_⟩ := hAll g
  have hf₀ := (finite_ratios_of_frame K R ρ (hComp false) (a false) ha g 0).symm.trans h₀
  have hf₁ := (finite_ratios_of_frame K R ρ (hComp false) (a false) ha g 1).symm.trans h₁
  rw [hc false] at hf₀ hf₁
  exact generates_of_coefficient_one K R ρ true (hComp true) (a true) g
    ((hc true).trans (normalized_polynomial R c hf₀ hf₁))

end WP.AlgebraicGeometry.MarkedCurves
