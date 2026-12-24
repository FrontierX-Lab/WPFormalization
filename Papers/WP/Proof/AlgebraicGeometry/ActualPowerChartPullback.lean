import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartMapDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualGradedChartMorphism

/-! Naturality of the homogeneous localizations for arbitrary pullbacks
of a framed line whose actual source is recovered by comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X)

private abbrev P (i : ι) := f ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O u f
private abbrev g := actualZariskiLineSectionRing_grade O u
private abbrev h := actualZariskiLineSectionRing_grade (P O f) (v O u f)
private abbrev T (d : ℕ) := actualZariskiLinePowerSections_pullback O u f d

private abbrev D (d : ℕ) (s : actualZariskiLinePowerSections O u d) (i : ι) :=
  actualZariskiLinePowerSections_chartOpen O u s i

private abbrev E (d : ℕ) (s : actualZariskiLinePowerSections O u d) (i : ι) :=
  actualZariskiLinePowerSections_chartOpen (P O f) (v O u f) (T O u f d s) i

private theorem chartOpen_eq (d : ℕ) (s : actualZariskiLinePowerSections O u d) (i : ι) :
    E O u f d s i = f ⁻¹ᵁ D O u d s i := by
  change Y.basicOpen (f.app ((⊤ : X.Opens) ⊓ O i) (s.val i)) = f ⁻¹ᵁ X.basicOpen (s.val i)
  exact (Scheme.preimage_basicOpen f (s.val i)).symm

private theorem chartEval_pullback
    (d : ℕ) (s : actualZariskiLinePowerSections O u d) (i : ι) (n : ℕ)
    (x : actualZariskiLineSectionRing O u) (hx : x ∈ g O u n) :
    actualZariskiLineSectionRing_chartOpenEval (P O f) (v O u f) (T O u f d s) i
        (actualZariskiLineSectionRing_gradedPullback O u f x) =
      f.appLE _ _ (chartOpen_eq O u f d s i).le
        (actualZariskiLineSectionRing_chartOpenEval O u s i x) := by
  obtain ⟨b, rfl⟩ := hx
  let D₀ := D O u d s i
  let D₁ := E O u f d s i
  let W := (⊤ : X.Opens) ⊓ O i
  let t := T O u f d s
  let e₀ : D₀ ≤ W := X.basicOpen_le (f := s.val i)
  let e₁ : D₁ ≤ f ⁻¹ᵁ W := Y.basicOpen_le (f := t.val i)
  let e : D₁ ≤ f ⁻¹ᵁ D₀ := (chartOpen_eq O u f d s i).le
  have hApp : (X.presheaf.map (homOfLE e₀).op) ≫ f.appLE D₀ D₁ e =
      f.app W ≫ Y.presheaf.map (homOfLE e₁).op := by
    rw [f.map_appLE, f.app_eq_appLE, f.appLE_map]
  change actualZariskiLineSectionRing_chartOpenEval (P O f) (v O u f) t i
      (actualZariskiLineSectionRing_pullback O u f
        (DirectSum.of (actualZariskiLinePowerSections O u) n b)) =
    f.appLE D₀ D₁ e (actualZariskiLineSectionRing_chartOpenEval O u s i
      (DirectSum.of (actualZariskiLinePowerSections O u) n b))
  rw [actualZariskiLineSectionRing_pullback_of]
  unfold actualZariskiLineSectionRing_chartOpenEval
  rw [RingHom.comp_apply, actualZariskiLineSectionRing_chart_of,
    RingHom.comp_apply, actualZariskiLineSectionRing_chart_of]
  exact (ConcreteCategory.congr_hom hApp (b.val i)).symm

private abbrev coeff {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) :=
  actualZariskiLineSectionRing_gradeInclusion W w d s

private theorem coeff_mem {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) :
    coeff W w s ∈ actualZariskiLineSectionRing_grade W w d :=
  ⟨s, rfl⟩

private abbrev chart {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) (i : I) :=
  actualZariskiLinePowerSections_chartOpen W w s i

private abbrev chartEval {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) (i : I) :=
  actualZariskiLineSectionRing_chartOpenEval W w s i

private theorem evalUnit {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) (i : I) :
    IsUnit (chartEval W w s i (coeff W w s)) := by
  unfold chartEval actualZariskiLineSectionRing_chartOpenEval
  rw [RingHom.comp_apply]
  change IsUnit ((Z.presheaf.map (homOfLE (Z.basicOpen_le (f := s.val i))).op).hom
    (actualZariskiLineSectionRing_chart W w i
      (DirectSum.of (actualZariskiLinePowerSections W w) d s)))
  rw [actualZariskiLineSectionRing_chart_of]
  exact Z.toRingedSpace.isUnit_res_basicOpen (s.val i)

private theorem chartMap_denominator {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d)
    (i : I) (hd : 0 < d) (x : actualZariskiLineSectionRing W w)
    (hx : x = coeff W w s) (hxdeg : x ∈ actualZariskiLineSectionRing_grade W w d) :
    actualZariskiLineSectionProj_chartMap W w s i hd =
      (chart W w s i).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (actualHomogeneousAwayEvaluation
          (G := actualZariskiLineSectionRing_grade W w)
          (chartEval W w s i) x (hx.symm ▸ evalUnit W w s i))) ≫
        Proj.awayι (actualZariskiLineSectionRing_grade W w) x hxdeg hd := by
  subst x
  rfl

private abbrev sourceComparison (hu : ∀ i j, IsUnit (u i j))
    (hc : actualZariskiLineSectionProj_hasPositiveCover O u) :=
  actualZariskiLineSectionProj_comparison O u hu hc

private abbrev targetComparison (hu : ∀ i j, IsUnit (u i j))
    (hc : actualZariskiLineSectionProj_hasPositiveCover O u) :=
  actualZariskiLineSectionProj_comparison (P O f) (v O u f)
    (fun i j => (hu i j).map (f.app (O i ⊓ O j)).hom)
    (actualZariskiLineSectionProj_hasPositiveCover_pullback O u f hc)

private abbrev φ := actualZariskiLineSectionRing_gradedPullback O u f

set_option maxHeartbeats 1300000 in
-- The basic-open formula only uses localization at this one positive section.
/-- If the actual comparison identifies the pulled scheme with its section
Proj, the original projection is given chartwise by localization of the
pulled section map. No flatness condition on the morphism is required. -/
theorem actualPowerChartMap_pullback
    (hu : ∀ i j, IsUnit (u i j)) (hc : actualZariskiLineSectionProj_hasPositiveCover O u)
    [IsIso (targetComparison O u f hu hc)]
    (π : Proj (h O u f) ⟶ Proj (g O u))
    (hπ : targetComparison O u f hu hc ≫ π = f ≫ sourceComparison O u hu hc)
    {d : ℕ} (hd : 0 < d) (s : actualZariskiLinePowerSections O u d) :
    let x := coeff O u s
    let hx : x ∈ g O u d := coeff_mem O u s
    Proj.awayι (h O u f) (φ O u f x) ((φ O u f).map_mem hx) hd ≫ π =
      Spec.map (CommRingCat.ofHom (Away.map (φ O u f) x)) ≫ Proj.awayι (g O u) x hx hd := by
  intro x hx
  let t := T O u f d s
  let z := φ O u f x
  have ht : z = coeff (P O f) (v O u f) t :=
    actualZariskiLineSectionRing_pullback_of O u f d s
  let hu' := fun i j => (hu i j).map (f.app (O i ⊓ O j)).hom
  let hc' := actualZariskiLineSectionProj_hasPositiveCover_pullback O u f hc
  apply actualPowerChartMap_ext (P O f) (v O u f) hu' hc' hd t z ht
  intro i
  let a := f.appLE _ _ (chartOpen_eq O u f d s i).le
  let r := chartEval O u s i
  let r' := chartEval (P O f) (v O u f) t i
  have hu₀ : IsUnit (r x) := evalUnit O u s i
  have hu₁ : IsUnit (r' z) := ht.symm ▸ evalUnit (P O f) (v O u f) t i
  let l := actualHomogeneousAwayEvaluation (G := g O u) r x hu₀
  let l' := actualHomogeneousAwayEvaluation (G := h O u f) r' z hu₁
  let q := (E O u f d s i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom l')
  have he : l'.comp (Away.map (φ O u f) x) = a.hom.comp l :=
    actualHomogeneousAwayEvaluation_natural (φ O u f) r r' a.hom x hx hu₀
      (chartEval_pullback O u f d s i)
  have hq : q ≫ Proj.awayι (h O u f) z ((φ O u f).map_mem hx) hd =
      (E O u f d s i).ι ≫ targetComparison O u f hu hc := by
    unfold q targetComparison
    rw [Category.assoc, actualZariskiLineSectionProj_comparison_chart]
    exact (chartMap_denominator (P O f) (v O u f) t i hd z ht _).symm
  have hbase : (E O u f d s i).ι ≫ f ≫ sourceComparison O u hu hc =
      q ≫ Spec.map (CommRingCat.ofHom (Away.map (φ O u f) x)) ≫
        Proj.awayι (g O u) x hx hd := by
    let w := (chartOpen_eq O u f d s i).le
    rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι f w, Category.assoc]
    unfold sourceComparison
    rw [actualZariskiLineSectionProj_comparison_chart O u hu hc s i hd,
      chartMap_denominator O u s i hd x rfl hx]
    unfold q
    rw [← Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc f _ _ w, Category.assoc,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    exact congrArg (fun b => (E O u f d s i).toSpecΓ ≫ Spec.map b ≫
      Proj.awayι (g O u) x hx hd) (CommRingCat.hom_ext he.symm)
  change q ≫ Proj.awayι (h O u f) z ((φ O u f).map_mem hx) hd ≫ π = _
  rw [← Category.assoc, hq, Category.assoc, hπ]
  exact hbase

private theorem cancelPreimage {V W : Scheme.{0}} (e : V ⟶ W) [IsIso e]
    (a b : W.Opens) (hab : e ⁻¹ᵁ a = e ⁻¹ᵁ b) : a = b := by
  have he := congrArg (fun U => inv e ⁻¹ᵁ U) hab
  simpa only [← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage] using he

set_option maxHeartbeats 1250000 in
-- Both assertions use the same comparison on the original framed schemes.
/-- The morphism obtained from the actual pullback has the full chart
description, including the inverse image of each positive basic open. -/
theorem actualGradedChartMorphism_sectionPullback
    (hu : ∀ i j, IsUnit (u i j)) (hc : actualZariskiLineSectionProj_hasPositiveCover O u)
    [IsIso (targetComparison O u f hu hc)]
    (π : Proj (h O u f) ⟶ Proj (g O u))
    (hπ : targetComparison O u f hu hc ≫ π = f ≫ sourceComparison O u hu hc) :
    ActualGradedChartMorphism (φ O u f) π where
  opens := by
    rintro d _ ⟨s, rfl⟩ hd
    let t := T O u f d s
    have he : φ O u f (coeff O u s) = coeff (P O f) (v O u f) t :=
      actualZariskiLineSectionRing_pullback_of O u f d s
    change π ⁻¹ᵁ Proj.basicOpen (g O u) (coeff O u s) =
      Proj.basicOpen (h O u f) (φ O u f (coeff O u s))
    apply cancelPreimage (targetComparison O u f hu hc)
    rw [he, ← Scheme.Hom.comp_preimage, hπ, Scheme.Hom.comp_preimage]
    unfold sourceComparison targetComparison
    rw [actualZariskiLineSectionProj_comparison_preimage O u s hd,
      actualZariskiLineSectionProj_comparison_preimage (P O f) (v O u f) t hd]
    change f ⁻¹ᵁ (⨆ i, D O u d s i) = ⨆ i, E O u f d s i
    rw [Scheme.Hom.preimage_iSup]
    exact iSup_congr fun i => (chartOpen_eq O u f d s i).symm
  chart := by
    rintro d _ ⟨s, rfl⟩ hd
    exact actualPowerChartMap_pullback O u f hu hc π hπ hd s

end WP.AlgebraicGeometry.MarkedCurves
