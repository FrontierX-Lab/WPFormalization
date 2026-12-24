import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableOpenUniversalProperty
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! Reading an open on a chart as a test of the actual unmarked-stability locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Isomorphism on the chart above an open of its base implies isomorphism on the
pullback of the original map along the composite test. -/
theorem actualIsIso_of_cartesianChartRestrict
    {X Y S A B T : Scheme.{0}} {c : X ⟶ Y} {q : Y ⟶ S} {a : T ⟶ S}
    {u : A ⟶ X} {v : B ⟶ Y} {d : A ⟶ B} {r : B ⟶ T}
    (H : IsPullback u d c v) (K : IsPullback v r q a) (V : T.Opens)
    (hV : IsIso (d ∣_ (r ⁻¹ᵁ V)))
    {P : Scheme.{0}} {l : P ⟶ X} {e : P ⟶ pullback q (V.ι ≫ a)}
    (M : IsPullback l e c (pullback.fst q (V.ι ≫ a))) : IsIso e := by
  let W := r ⁻¹ᵁ V
  let b := W.ι ≫ v
  have R : IsPullback b (r ∣_ V) q (V.ι ≫ a) :=
    (isPullback_morphismRestrict r V).flip.paste_horiz K
  have L : IsPullback ((d ⁻¹ᵁ W).ι ≫ u) (d ∣_ W) c b :=
    (isPullback_morphismRestrict d W).flip.paste_horiz H
  have N : IsPullback l (e ≫ R.isoPullback.inv) c b := by
    apply M.of_iso' (Iso.refl _) (Iso.refl _) R.isoPullback (Iso.refl _)
    · simp
    · simp
    · simp
    · exact R.isoPullback_hom_fst.trans (Category.comp_id _).symm
  let _ : IsIso (L.isoPullback.hom ≫ pullback.snd c b) := by
    rw [L.isoPullback_hom_snd]
    exact hV
  let _ : IsIso (pullback.snd c b) := IsIso.of_isIso_comp_left L.isoPullback.hom _
  let _ : IsIso (e ≫ R.isoPullback.inv) := by
    rw [← N.isoPullback_hom_snd]
    infer_instance
  exact IsIso.of_isIso_comp_right e R.isoPullback.inv

/-- It suffices that each stable point has an open test on which the unmarked
family has finite geometric stabilizers. -/
theorem actualForgetOnlyMarkStableLocus_isOpen_of_tests {S : Scheme.{0}} {g : ℕ}
    (F : StableMarkedCurveFamily S g 1)
    (h : ∀ z ∈ actualForgetOnlyMarkStableLocus F, ∃ (T : Scheme.{0}) (a : T ⟶ S),
      IsOpenImmersion a ∧ z ∈ Set.range a ∧ HasFiniteGeometricAutomorphisms
        (actualPointedPrestableForgetLast (n := 0) (cartesianStableFamily F a).prestable)) :
    IsOpen (actualForgetOnlyMarkStableLocus F) := by
  apply actualForgetOnlyMarkStableLocus_isOpen_of_neighbourhood F
  intro z hz
  obtain ⟨T, a, ha, hza, hF⟩ := h z hz
  exact ⟨a.opensRange, hza, (actualForgetOnlyMark_geometricAutomorphisms_iff_range F a).mp hF⟩

end WP.AlgebraicGeometry.MarkedCurves
