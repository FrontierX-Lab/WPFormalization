import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjProducts
import Mathlib.AlgebraicGeometry.Gluing

/-! When actual positive sections cover the original scheme, their
literal maps glue to the scheme's map to the actual section Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev PosSection := Σ d : ℕ, {_s : actualZariskiLinePowerSections O u d // 0 < d}
private abbrev Chart := PosSection O u × ι

private abbrev chartOpen (a : Chart O u) :=
  actualZariskiLinePowerSections_chartOpen O u (d := a.1.1) a.1.2.val a.2

/-- Positive powers cover the original scheme if their true
local nonvanishing opens contain every original point. -/
def actualZariskiLineSectionProj_hasPositiveCover : Prop :=
  ∀ x : X, ∃ d : ℕ, ∃ (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
    ∃ i : ι, x ∈ actualZariskiLinePowerSections_chartOpen O u (d := d) s i

private def sectionCover (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) :
    X.OpenCover :=
  Scheme.Cover.mkOfCovers (Chart O u) (fun a => (chartOpen O u a).toScheme)
    (fun a => (chartOpen O u a).ι)
    (by
      intro x
      obtain ⟨d, hd, s, i, hi⟩ := hcover x
      exact ⟨(⟨d, ⟨s, hd⟩⟩, i), ⟨⟨x, hi⟩, rfl⟩⟩)
    (fun _ => inferInstance)

private abbrev q := Proj (actualZariskiLineSectionRing_grade O u)

private def onChart (a : Chart O u) : (chartOpen O u a).toScheme ⟶ q O u :=
  actualZariskiLineSectionProj_chartMap O u (d := a.1.1) a.1.2.val a.2 a.1.2.property

private theorem onChart_compatible (hu : ∀ i j, IsUnit (u i j))
    (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) (a b : Chart O u) :
    pullback.fst ((sectionCover O u hcover).f a) ((sectionCover O u hcover).f b) ≫
        onChart O u a =
      pullback.snd ((sectionCover O u hcover).f a) ((sectionCover O u hcover).f b) ≫
        onChart O u b := by
  change pullback.fst (chartOpen O u a).ι (chartOpen O u b).ι ≫ onChart O u a =
    pullback.snd (chartOpen O u a).ι (chartOpen O u b).ι ≫ onChart O u b
  let h := isPullback_opens_inf (chartOpen O u a) (chartOpen O u b)
  apply (cancel_epi h.isoPullback.hom).mp
  rw [← Category.assoc, ← Category.assoc h.isoPullback.hom,
    h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  exact actualZariskiLineSectionProj_chartMap_pair O u a.1.2.val b.1.2.val a.2 b.2
    a.1.2.property b.1.2.property (hu a.2 b.2) inf_le_left inf_le_right

/-- The actual original scheme maps to its section Proj whenever the
true positive sections generate everywhere. -/
def actualZariskiLineSectionProj_comparison (hu : ∀ i j, IsUnit (u i j))
    (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) :
    X ⟶ q O u :=
  (sectionCover O u hcover).glueMorphisms (onChart O u) (onChart_compatible O u hu hcover)

/-- The actual comparison to Proj restricts to the literal homogeneous
fraction evaluation on every original nonvanishing chart. -/
theorem actualZariskiLineSectionProj_comparison_chart (hu : ∀ i j, IsUnit (u i j))
    (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) {d : ℕ}
    (s : actualZariskiLinePowerSections O u d) (i : ι) (hd : 0 < d) :
    (actualZariskiLinePowerSections_chartOpen O u (d := d) s i).ι ≫
      actualZariskiLineSectionProj_comparison O u hu hcover =
    actualZariskiLineSectionProj_chartMap O u (d := d) s i hd :=
  (sectionCover O u hcover).ι_glueMorphisms _ _ (⟨d, ⟨s, hd⟩⟩, i)

/-- The comparison to Proj is over the actual original structural
map to the spectrum of the global functions. -/
theorem actualZariskiLineSectionProj_comparison_over (hu : ∀ i j, IsUnit (u i j))
    (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) :
    actualZariskiLineSectionProj_comparison O u hu hcover ≫
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade O u) = X.toSpecΓ := by
  apply (sectionCover O u hcover).hom_ext
  intro a
  change (chartOpen O u a).ι ≫ (actualZariskiLineSectionProj_comparison O u hu hcover ≫
    gradedProjToCoefficients (actualZariskiLineSectionRing_grade O u)) =
    (chartOpen O u a).ι ≫ X.toSpecΓ
  rw [← Category.assoc, actualZariskiLineSectionProj_comparison_chart]
  exact actualZariskiLineSectionProj_chartMap_over O u a.1.2.val a.2 a.1.2.property

end WP.AlgebraicGeometry
