import Papers.WP.Proof.AlgebraicGeometry.ActualValuedThreeShape

/-! Restrict a modification to a base-changed open and its unchanged complement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

namespace Triples

variable {S U V Z Y T M N : Scheme.{0}} {i : U ⟶ S} {k : V ⟶ S} {g : Z ⟶ U}
    (D : Patch i k g) {r : T ⟶ S} {s : Y ⟶ D.src} {f : Y ⟶ T}
    (hf : IsPullback s f D.down r) {b : M ⟶ U} {l : M ⟶ T}
    (hl : IsPullback b l i r)

include hf hl in
theorem outside (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range k) : Outside f l := by
  intro x
  rcases hc (r x) with ⟨u, hu⟩ | ⟨v, hv⟩
  · obtain ⟨m, _, hm⟩ := Scheme.exists_preimage_of_isPullback hl u x hu
    exact Or.inl ⟨m, hm⟩
  right
  let a := pullback.fst k r
  let j := pullback.snd k r
  have e : IsPullback (a ≫ D.outside) (𝟙 _) D.down (j ≫ r) := by
    rw [← show a ≫ k = j ≫ r from pullback.condition]
    exact (IsPullback.of_vert_isIso (show CommSq a (𝟙 _) (𝟙 _) a from
      ⟨by simp⟩)).paste_horiz D.outer.flip
  obtain ⟨u, _, hu⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback k r) v x hv
  have h := e.of_right' hf
  let v' := hf.lift (a ≫ D.outside) (𝟙 _ ≫ j) e.w
  have hv' : v' ≫ f = j := (hf.lift_snd _ _ _).trans (Category.id_comp _)
  refine ⟨v' u, (congrArg (fun m => m u) hv').trans hu, ?_⟩
  intro z hz
  obtain ⟨t, ht, ht'⟩ := Scheme.exists_preimage_of_isPullback h z u (hz.trans hu.symm)
  change t = u at ht'
  exact ht' ▸ (show v' t = z from ht)

include hf hl in
theorem inside {j : N ⟶ Y} {p : N ⟶ M} (hj : IsPullback j p f l) :
    ∃ t : N ⟶ Z, IsPullback t p g b ∧ IsPullback j t s D.inside := by
  have h := hj.paste_horiz hf
  rw [← hl.w] at h
  let t := D.inner.flip.lift (j ≫ s) (p ≫ b) (by rw [Category.assoc]; exact h.w)
  have ht : t ≫ D.inside = j ≫ s := D.inner.flip.lift_fst _ _ _
  have ht' : t ≫ g = p ≫ b := D.inner.flip.lift_snd _ _ _
  refine ⟨t, ?_, ?_⟩
  · apply IsPullback.of_right _ ht' D.inner.flip
    rw [ht]
    exact h
  have h' := hj.paste_vert hl.flip
  rw [← hf.w, ← ht'] at h'
  exact h'.of_bot ht.symm D.inner.flip

end Triples

end WP.AlgebraicGeometry.MarkedCurves.SepTree
