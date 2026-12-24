import Papers.WP.Proof.External.Classical.ActualInverseSectionPencil

/-! Moving a divisor off finitely many geometric or nonrational points of the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {L : W.Modules}

variable (q : W ⟶ Spec (CommRingCat.of K))

/-- At a point where one of the two sections is nonzero, at most one
ground parameter can give a zero of the pencil. -/
theorem sectionPencil_bad_parameters (s t : L ⟶ unit W) (x : W)
    (h : DualSectionNonzeroAt s x ∨ DualSectionNonzeroAt t x) :
    {a : K | ¬ DualSectionNonzeroAt (sectionPencil q s t a) x}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have vanish (U : W.affineOpens) (hx : x ∈ U.val) (z : Γ(L, U.val)) :
      W.evaluation U.val x hx (Scheme.Modules.Hom.app s U.val z) = 0 ∧
      W.evaluation U.val x hx (Scheme.Modules.Hom.app t U.val z) = 0 := by
    let p := (affineGroundConstants q U.val ≫ W.evaluation U.val x hx).hom
    have hp : p a ≠ p b := fun h' => hab (p.injective h')
    have h₁ := not_ne_iff.mp fun h' => ha ⟨U, hx, z, h'⟩
    have h₂ := not_ne_iff.mp fun h' => hb ⟨U, hx, z, h'⟩
    rw [sectionPencil_value] at h₁ h₂
    have ht : W.evaluation U.val x hx (Scheme.Modules.Hom.app t U.val z) = 0 := by
      by_contra h'
      exact hp (mul_left_cancel₀ h' (add_left_cancel (h₁.trans h₂.symm)))
    rw [ht, zero_mul, add_zero] at h₁
    exact ⟨h₁, ht⟩
  rcases h with ⟨U, hx, z, hz⟩ | ⟨U, hx, z, hz⟩
  · exact hz (vanish U hx z).1
  · exact hz (vanish U hx z).2

include q in
/-- A single global section avoids any specified finite set, using the
infinitude of the base field and ordinary generation at individual points. -/
theorem DualGenerated.avoid [Infinite K] (h : DualGenerated L) {S : Set W} (hs : S.Finite) :
    ∃ s : L ⟶ unit W, ∀ x ∈ S, DualSectionNonzeroAt s x := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ hx => False.elim hx⟩
  | @insert x S _ hS ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := h x
    let bad (y : W) := {a : K | ¬ DualSectionNonzeroAt (sectionPencil q s t a) y}
    have hb : (⋃ y ∈ insert x S, bad y).Finite := by
      apply (hS.insert x).biUnion
      intro y hy
      apply Set.Subsingleton.finite
      apply sectionPencil_bad_parameters
      exact (Set.mem_insert_iff.mp hy).elim (fun e => .inr (e.symm ▸ ht)) (fun i => .inl (hs y i))
    obtain ⟨a, ha⟩ := hb.exists_notMem
    exact ⟨sectionPencil q s t a, fun y hy => by
      by_contra h'
      exact ha (Set.mem_biUnion hy (show a ∈ bad y from h'))⟩

end WP.NefFoundations
