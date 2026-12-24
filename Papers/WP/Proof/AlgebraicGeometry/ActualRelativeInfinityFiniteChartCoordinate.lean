import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityNormalizedSections

/-! The two finite marked values determine the full polynomial coordinate
of the original dual of the infinity ideal. -/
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
private abbrev j := polynomialChart K K (ρ K) false
private abbrev Z := Spec (CommRingCat.of (Polynomial K))
private abbrev M := ideal (chartMark K K (ρ K) true 0)
private abbrev D := homSheaf (L K) (M K) (unit (L K))
private abbrev d := inclusion (chartMark K K (ρ K) true 0)
private abbrev t₀ : unit (L K) ⟶ D K := actualFunctionalUnitSection (d K)

private theorem model_mark_eval (r : K) (g : M K ⟶ unit (L K))
    [IsIso (pull (j K) (t₀ K))]
    [hMark : IsIso (pull (chartMark K K (ρ K) false r) (t₀ K))] :
    actualMarkedLineRatio (t₀ K) (chartMark K K (ρ K) false r)
      (actualFunctionalUnitSection g) =
      Polynomial.eval r (actualMarkedLineRatio (t₀ K) (j K) (actualFunctionalUnitSection g)) := by
  let c := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r))
  let : IsIso (pull (c ≫ j K) (t₀ K)) := hMark
  change (Scheme.ΓSpecIso _).hom (unitCoefficient (pull (c ≫ j K) (actualFunctionalUnitSection g) ≫
    inv (pull (c ≫ j K) (t₀ K)))) = _
  rw [actualMarkedLinePullSection_ratio_comp]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Polynomial.evalRingHom r))) _

private theorem identity_from_coefficient {Y : Scheme.{0}} (a : unit Y ⟶ unit Y)
    (h : unitCoefficient a = 1) : a = 𝟙 _ :=
  (actualGlobalUnitSectionEquiv (unit Y)).injective h

private theorem affine_ratio_in_frame {Y : Scheme.{0}} {N : Y.Modules}
    (q : Z K ⟶ Y) (s t : unit Y ⟶ N)
    (e : (Scheme.Modules.pullback q).obj N ≅ unit (Z K))
    (hs : pull q s ≫ e.hom = 𝟙 _)
    (a : unit (Z K) ⟶ unit (Z K)) (ht : pull q t ≫ e.hom = a) :
    ∃ _ : IsIso (pull q s), actualMarkedLineRatio s q t =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).hom (unitCoefficient a) := by
  let : IsIso (pull q s ≫ e.hom) := by rw [hs]; infer_instance
  let hIso : IsIso (pull q s) := IsIso.of_isIso_comp_right _ e.hom
  let : IsIso (pull q s) := hIso
  have he : inv (pull q s) = e.hom := by
    apply (cancel_epi (pull q s)).mp
    rw [IsIso.hom_inv_id, hs]
  exact ⟨hIso, by rw [actualMarkedLineRatio, he, ht]⟩

private theorem affine_polynomial_eq_X (p : Polynomial K) (a b : K)
    (h : p = Polynomial.C a + Polynomial.C b * X)
    (h₀ : Polynomial.eval 0 p = 0) (h₁ : Polynomial.eval 1 p = 1) : p = X := by
  rw [h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero] at h₀
  rw [h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, Polynomial.eval_X, mul_one, h₀, zero_add] at h₁
  rw [h, h₀, h₁, map_zero, map_one, one_mul, zero_add]

private abbrev frameType :=
  unit (Z K) ≅ (Scheme.Modules.pullback (j K)).obj (M K)

private abbrev coeff (a : frameType K) (g : M K ⟶ unit (L K)) :=
  infinityIdealFunctional_polynomial K K (ρ K) false a g

private theorem linear_data (g : M K ⟶ unit (L K)) :
    ∃ (a : frameType K) (c : K × K),
      coeff K a (d K) = 1 ∧ coeff K a g = Polynomial.C c.1 + Polynomial.C c.2 * X := by
  obtain ⟨a, ha, _, hAll⟩ := exists_originalInfinityFunctional_degreeOne_coordinates K K (ρ K)
  obtain ⟨c, hc, _⟩ := hAll g
  exact ⟨a false, c, ha, hc.1⟩

private theorem inclusion_in_frame (a : frameType K) (ha : coeff K a (d K) = 1) :
    a.hom ≫ pullUnitFunctional (j K) (d K) = 𝟙 _ := by
  apply identity_from_coefficient
  let I := Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))
  apply I.commRingCatIsoToRingEquiv.injective
  change coeff K a (d K) = I.hom 1
  rw [ha, map_one]

private def chart_equiv [IsIso (comparison (j K) (M K) (unit (L K)))] (a : frameType K) :
    (Scheme.Modules.pullback (j K)).obj (D K) ≅ unit (Z K) :=
  asIso (comparison (j K) (M K) (unit (L K))) ≪≫
    homIso (Z K) a.symm (unitPullbackIso (j K)) ≪≫ homUnitIso (Z K) (unit (Z K))

private theorem chart_equiv_apply [IsIso (comparison (j K) (M K) (unit (L K)))]
    (a : frameType K) (g : M K ⟶ unit (L K)) :
    pull (j K) (actualFunctionalUnitSection g) ≫ (chart_equiv K a).hom =
      a.hom ≫ pullUnitFunctional (j K) g :=
  actualRelativeInfinity_chartDualFrame K false a g

private theorem ratio_read [IsIso (comparison (j K) (M K) (unit (L K)))]
    (a : frameType K) (ha : coeff K a (d K) = 1) (g : M K ⟶ unit (L K)) :
    ∃ _ : IsIso (pull (j K) (t₀ K)),
      actualMarkedLineRatio (t₀ K) (j K) (actualFunctionalUnitSection g) = coeff K a g :=
  affine_ratio_in_frame K (j K) (t₀ K) (actualFunctionalUnitSection g) (chart_equiv K a)
    ((chart_equiv_apply K a (d K)).trans (inclusion_in_frame K a ha))
    (a.hom ≫ pullUnitFunctional (j K) g) (chart_equiv_apply K a g)

set_option maxHeartbeats 1500000 in
-- The finite chart coefficient comes from the actual original whole functional.
/-- The normalized finite marked ratios determine the full scheme coordinate
on the genuine affine chart of the model. -/
theorem actualRelativeInfinity_finiteChart_ratio_eq_X
    (hComp : IsIso (comparison (j K) (M K) (unit (L K))))
    (g : M K ⟶ unit (L K))
    [IsIso (pull (chartMark K K (ρ K) false 0) (t₀ K))]
    [IsIso (pull (chartMark K K (ρ K) false 1) (t₀ K))]
    (h₀ : actualMarkedLineRatio (t₀ K) (chartMark K K (ρ K) false 0)
      (actualFunctionalUnitSection g) = 0)
    (h₁ : actualMarkedLineRatio (t₀ K) (chartMark K K (ρ K) false 1)
      (actualFunctionalUnitSection g) = 1) :
    ∃ _ : IsIso (pull (j K) (t₀ K)),
      actualMarkedLineRatio (t₀ K) (j K) (actualFunctionalUnitSection g) = X := by
  let : IsIso (comparison (j K) (M K) (unit (L K))) := hComp
  obtain ⟨a, c, ha, hc⟩ := linear_data K g
  obtain ⟨hIso, hRatio⟩ := ratio_read K a ha g
  let : IsIso (pull (j K) (t₀ K)) := hIso
  refine ⟨hIso, affine_polynomial_eq_X K _ c.1 c.2 (hRatio.trans hc) ?_ ?_⟩
  · exact (model_mark_eval K 0 g).symm.trans h₀
  · exact (model_mark_eval K 1 g).symm.trans h₁

end WP.AlgebraicGeometry.MarkedCurves
