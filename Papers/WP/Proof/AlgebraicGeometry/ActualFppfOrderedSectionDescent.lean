import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! Original ordered sections descend on an actual scheme that has
already been descended along the fppf cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The original Cartesian sections are the pullbacks of uniquely
determined ordered sections on the descended total scheme. -/
theorem existsUnique_original_cartesianMarks_of_fppf {S T X : Scheme.{0}} {n : ℕ}
    (p : X ⟶ S) (u : T ⟶ S) [Flat u] [Surjective u] [LocallyOfFinitePresentation u]
    (m : Fin n → (T ⟶ pullback p u)) (hm : ∀ i, m i ≫ pullback.snd p u = 𝟙 T)
    (h : ∀ i, pullback.fst u u ≫ m i ≫ pullback.fst p u =
      pullback.snd u u ≫ m i ≫ pullback.fst p u) :
    ∃! s : Fin n → (S ⟶ X), ∃ hs : ∀ i, s i ≫ p = 𝟙 S,
      ∀ i, cartesianMarks p u s hs i = m i := by
  let t (i : Fin n) := m i ≫ pullback.fst p u
  have hEq (i : Fin n) {V : Scheme.{0}} (l r : V ⟶ T) (he : l ≫ u = r ≫ u) :
      l ≫ t i = r ≫ t i := by
    have ee := congrArg (fun a : pullback u u ⟶ X => pullback.lift l r he ≫ a) (h i)
    simpa only [t, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] using ee
  let _ : EffectiveEpi u := inferInstance
  let s (i : Fin n) := EffectiveEpi.desc u (t i) (hEq i)
  have hRead (i : Fin n) : u ≫ s i = t i := EffectiveEpi.fac u (t i) (hEq i)
  have hs (i : Fin n) : s i ≫ p = 𝟙 S := by
    apply (cancel_epi u).mp
    rw [← Category.assoc, hRead]
    change (m i ≫ pullback.fst p u) ≫ p = u ≫ 𝟙 S
    rw [Category.assoc, pullback.condition, ← Category.assoc, hm,
      Category.id_comp, Category.comp_id]
  refine ⟨s, ⟨hs, fun i => ?_⟩, fun s' hS' => ?_⟩
  · apply pullback.hom_ext
    · rw [cartesianMarks_fst]
      exact hRead i
    · rw [cartesianMarks_snd, hm]
  · obtain ⟨hs', hS'⟩ := hS'
    funext i
    apply (cancel_epi u).mp
    rw [← cartesianMarks_fst p u s' hs' i, hS' i, hRead]

end WP.AlgebraicGeometry.MarkedCurves
