import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjComparisonNaturality

/-! The original map to the section Proj commutes with the literal
pullback of the original frame coefficients and homogeneous sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped DirectSum

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X)

private abbrev P (i : ι) := f ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O u f
private abbrev g := actualZariskiLineSectionRing_grade O u
private abbrev h := actualZariskiLineSectionRing_grade (P O f) (v O u f)
private abbrev T (d : ℕ) := actualZariskiLinePowerSections_pullback O u f d

/-- The literal pullback of homogeneous section coordinates is a graded ring map. -/
def actualZariskiLineSectionRing_gradedPullback : g O u →+*ᵍ h O u f where
  toRingHom := actualZariskiLineSectionRing_pullback O u f
  map_mem := by
    rintro d x ⟨s, rfl⟩
    change actualZariskiLineSectionRing_pullback O u f
      (DirectSum.of (actualZariskiLinePowerSections O u) d s) ∈ h O u f d
    rw [actualZariskiLineSectionRing_pullback_of]
    exact ⟨T O u f d s, rfl⟩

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

/-- Positive section coverage is preserved by the literal inherited frames
on the actual pulled curve. -/
theorem actualZariskiLineSectionProj_hasPositiveCover_pullback
    (hO : actualZariskiLineSectionProj_hasPositiveCover O u) :
    actualZariskiLineSectionProj_hasPositiveCover (P O f) (v O u f) := by
  intro y
  obtain ⟨d, hd, s, i, hy⟩ := hO (f y)
  refine ⟨d, hd, T O u f d s, i, ?_⟩
  change y ∈ E O u f d s i
  rw [chartOpen_eq]
  exact hy

/-- The actual comparison to the inherited section Proj is natural
along the original morphism of schemes. -/
theorem actualZariskiLineSectionProj_comparison_pullback
    (hI : HomogeneousIdeal.irrelevant (h O u f) ≤
      (HomogeneousIdeal.irrelevant (g O u)).map (actualZariskiLineSectionRing_gradedPullback O u f))
    (hu : ∀ i j, IsUnit (u i j)) (hO : actualZariskiLineSectionProj_hasPositiveCover O u) :
    actualZariskiLineSectionProj_comparison (P O f) (v O u f)
        (fun i j => (hu i j).map (f.app (O i ⊓ O j)).hom)
        (actualZariskiLineSectionProj_hasPositiveCover_pullback O u f hO) ≫
      Proj.map (actualZariskiLineSectionRing_gradedPullback O u f) hI =
    f ≫ actualZariskiLineSectionProj_comparison O u hu hO := by
  have hCover (y : Y) :
      ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d) (i : ι),
        y ∈ E O u f d s i := by
    obtain ⟨d, hd, s, i, hy⟩ := hO (f y)
    exact ⟨d, hd, s, i, (chartOpen_eq O u f d s i).ge hy⟩
  apply actualZariskiLineSectionProj_hom_ext_of_pulledCover
    (P O f) (v O u f) (A := actualZariskiLinePowerSections O u)
    (fun d s => T O u f d s) hCover
  intro d hd s i
  let t := T O u f d s
  have e := actualZariskiLineSectionProj_chartMap_natural O u (P O f) (v O u f) f
    (actualZariskiLineSectionRing_gradedPullback O u f) hI hd s t
    (actualZariskiLineSectionRing_pullback_of O u f d s) i i
    (chartOpen_eq O u f d s i).le (chartEval_pullback O u f d s i)
  rw [← Category.assoc, actualZariskiLineSectionProj_comparison_chart (P O f) (v O u f)
      _ _ t i hd, e, ← actualZariskiLineSectionProj_comparison_chart O u hu hO s i hd,
    ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

end WP.AlgebraicGeometry
