import Papers.WP.Proof.AlgebraicGeometry.ActualFunctionalUnitSection
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityFunctionalGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualUnitSectionGeneratorCover

/-! The actual dual of the infinity ideal has whole sections giving the
canonical coordinate on the original finite affine chart. -/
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

variable (K : Type) [Field K]
private abbrev ρ := Polynomial.evalRingHom (0 : K)
private abbrev L := Line K K (ρ K)
private abbrev j (b : Bool) := polynomialChart K K (ρ K) b
private abbrev Z := Spec (CommRingCat.of (Polynomial K))
private abbrev M := ideal (chartMark K K (ρ K) true 0)
private abbrev D := homSheaf (L K) (M K) (unit (L K))
private abbrev d := inclusion (chartMark K K (ρ K) true 0)
private abbrev t₀ : unit (L K) ⟶ D K := actualFunctionalUnitSection (d K)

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
-- The whole original dual section is evaluated in the true pulled frame.
/-- On either actual chart, the dual of the given ideal frame evaluates
the pulled original section as its original framed functional. -/
theorem actualRelativeInfinity_chartDualFrame (b : Bool)
    (a : unit (Z K) ≅ (Scheme.Modules.pullback (j K b)).obj (M K))
    (g : M K ⟶ unit (L K)) :
    pull (j K b) (actualFunctionalUnitSection g) ≫
        comparison (j K b) (M K) (unit (L K)) ≫
        (homIso (Z K) a.symm (unitPullbackIso (j K b))).hom ≫
        (homUnitIso (Z K) (unit (Z K))).hom =
      a.hom ≫ pullUnitFunctional (j K b) g := by
  let q := toBase K K (ρ K)
  let p := j K b ≫ q
  have hGround : j K b ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    have h : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
    simp only [h,Spec.map_id,Category.comp_id,p]
  exact affine_chart_dual_frame q p (j K b) hGround a g

private theorem model_mark_ratio {r : K} (g : M K ⟶ unit (L K))
    [IsIso (pull (j K false) (t₀ K))]
    [hMark : IsIso (pull (chartMark K K (ρ K) false r) (t₀ K))]
    (h : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).hom
      (unitCoefficient (pull (j K false) (actualFunctionalUnitSection g) ≫
        inv (pull (j K false) (t₀ K)))) = X) :
    actualMarkedLineRatio (t₀ K) (chartMark K K (ρ K) false r)
      (actualFunctionalUnitSection g) = r := by
  let c := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r))
  let : IsIso (pull (c ≫ j K false) (t₀ K)) := hMark
  change (Scheme.ΓSpecIso _).hom
    (unitCoefficient (pull (c ≫ j K false) (actualFunctionalUnitSection g) ≫
      inv (pull (c ≫ j K false) (t₀ K)))) = _
  rw [actualMarkedLinePullSection_ratio_comp]
  rw [show (Scheme.ΓSpecIso (CommRingCat.of K)).hom (c.appTop _) =
      Polynomial.evalRingHom r ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).hom _) from
    ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Polynomial.evalRingHom r))) _, h]
  exact Polynomial.eval_X

set_option maxHeartbeats 1500000 in
-- Both frames are the original polynomial ideal frames used to construct the section.
/-- A genuine whole section of the original model line gives ratio r at
every finite mark r and generates on its complete original infinity chart. -/
theorem exists_actualRelativeInfinity_normalizedSection
    (hComp : ∀ b, IsIso (comparison (j K b) (M K) (unit (L K)))) :
    ∃ (g : M K ⟶ unit (L K))
      (_ : IsIso (pull (j K true) (actualFunctionalUnitSection g)))
      (_ : ∀ r : K, IsIso (pull (chartMark K K (ρ K) false r) (t₀ K))),
      ∀ r : K, actualMarkedLineRatio (t₀ K) (chartMark K K (ρ K) false r)
        (actualFunctionalUnitSection g) = r := by
  obtain ⟨a,ha,_,_,he⟩ := exists_originalInfinityFunctional_has_polynomial_pair K K (ρ K)
  obtain ⟨g,hg,_⟩ := he (0,1)
  have hOne : infinityIdealFunctional_polynomial K K (ρ K) true (a true) g = 1 := by
    simpa only [infinityDegreeOnePolynomial, Prod.snd, Prod.fst, map_zero, map_one,
      zero_mul, add_zero] using hg true
  have hX : infinityIdealFunctional_polynomial K K (ρ K) false (a false) g = X := by
    simpa only [infinityDegreeOnePolynomial, Prod.snd, Prod.fst, map_zero, map_one,
      one_mul, zero_add] using hg false
  let I := Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))
  have hCoeff (b : Bool) (v : M K ⟶ unit (L K))
      (h : infinityIdealFunctional_polynomial K K (ρ K) b (a b) v = 1) :
      unitCoefficient ((a b).hom ≫ pullUnitFunctional (j K b) v) = 1 := by
    apply I.commRingCatIsoToRingEquiv.injective
    change infinityIdealFunctional_polynomial K K (ρ K) b (a b) v = I.hom 1
    rw [h,map_one]
  have hFun := coefficient_one_eq_identity _ (hCoeff true g hOne)
  let : IsIso ((a true).hom ≫ pullUnitFunctional (j K true) g) := by
    rw [hFun]
    infer_instance
  let : IsIso (pullUnitFunctional (j K true) g) := IsIso.of_isIso_comp_left (a true).hom _
  let : IsIso (comparison (j K true) (M K) (unit (L K))) := hComp true
  have hgTrue := actualFunctionalUnitSection_pullback_isIso (j K true) g
  let : IsIso (comparison (j K false) (M K) (unit (L K))) := hComp false
  let e := asIso (comparison (j K false) (M K) (unit (L K))) ≪≫
    homIso (Z K) (a false).symm (unitPullbackIso (j K false)) ≪≫
      homUnitIso (Z K) (unit (Z K))
  have he₀ : pull (j K false) (t₀ K) ≫ e.hom = 𝟙 _ :=
    (actualRelativeInfinity_chartDualFrame K false (a false) (d K)).trans
      (coefficient_one_eq_identity _ (hCoeff false (d K) ha))
  have he₁ : pull (j K false) (actualFunctionalUnitSection g) ≫ e.hom =
      (a false).hom ≫ pullUnitFunctional (j K false) g :=
    actualRelativeInfinity_chartDualFrame K false (a false) g
  let : IsIso (pull (j K false) (t₀ K) ≫ e.hom) := by
    rw [he₀]
    infer_instance
  let : IsIso (pull (j K false) (t₀ K)) := IsIso.of_isIso_comp_right _ e.hom
  have hInv : inv (pull (j K false) (t₀ K)) = e.hom := by
    apply (cancel_epi (pull (j K false) (t₀ K))).mp
    rw [IsIso.hom_inv_id,he₀]
  let hMark (r : K) : IsIso (pull (chartMark K K (ρ K) false r) (t₀ K)) := by
    let c := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r))
    have h : IsIso (pull c (pull (j K false) (t₀ K))) := by
      change IsIso ((unitPullbackIso c).inv ≫
        (Scheme.Modules.pullback c).map (pull (j K false) (t₀ K)))
      infer_instance
    exact (actualMarkedLinePullSection_isIso_comp_iff (j K false) c (t₀ K)).mp h
  refine ⟨g,hgTrue,hMark,fun r => ?_⟩
  let : IsIso (pull (chartMark K K (ρ K) false r) (t₀ K)) := hMark r
  apply model_mark_ratio K
  rw [hInv,he₁]
  exact hX

end WP.AlgebraicGeometry.MarkedCurves
