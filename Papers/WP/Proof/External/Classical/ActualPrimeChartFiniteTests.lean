import Papers.WP.Proof.External.Classical.ActualFiniteAssociatedSectionTests

/-! Only finitely many point tests outside a chosen prime equation are needed. -/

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

variable {T : Scheme.{0}}

variable {L : W.Modules} (hl : HasUnitFrames L) [IsIntegral W] [IsNoetherian W]

include hl in
/-- Around each point choose a frame with a regular denominator into the given open. -/
theorem local_finite_section_tests (U : W.Opens) (u : W) (hu : u ∈ U) (x : W) :
    ∃ (B : W.affineOpens) (r : Γ(W, B.val)) (S : Set W),
      x ∈ B.val ∧ W.basicOpen r ≤ U ∧ S.Finite ∧
      ∀ s : L ⟶ unit W, (∀ z ∈ S, DualSectionNonzeroAt s z) →
        ∀ a : Γ(W, B.val), a * r ∈ sectionImage s B.val → a ∈ sectionImage s B.val := by
  obtain ⟨O, hO, ho, ⟨F⟩⟩ := hl.affine_cover
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
  let B : W.affineOpens := ⟨O i, ho i⟩
  let _ : Nonempty B.val := ⟨⟨x, hi⟩⟩
  obtain ⟨z, hz, hz'⟩ := (U.isOpen.dense ⟨u, hu⟩).inter_open_nonempty _
    (O i).isOpen ⟨x, hi⟩
  obtain ⟨r, h, hr⟩ := (ho i).exists_basicOpen_le (V := U) ⟨z, hz'⟩ hz
  have hn : r ≠ 0 := by
    intro he
    rw [he, W.basicOpen_zero] at hr
    exact hr
  obtain ⟨S, hs, e⟩ := finite_tests_for_cancellation hl B (F i) r hn
  exact ⟨B, r, S, hi, h, hs, e⟩

include hl in
/-- One finite exceptional set works for every section of the inverse line.
A prime affine equation and avoiding that set suffice for integrality
of the full scheme cut, even off the chosen affine open. -/
theorem finite_tests_for_prime_chart (U : W.affineOpens) (u : W) (hu : u ∈ U.val) :
    ∃ S : Set W, S.Finite ∧ ∀ s : L ⟶ unit W, (∀ x ∈ S, DualSectionNonzeroAt s x) →
      (sectionImage s U.val).IsPrime → IsIntegral (inverseSectionIdeal s hl).subscheme := by
  classical
  choose B r S hx hv hs he using local_finite_section_tests hl U.val u hu
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover (fun x => ((B x).val : Set W))
    (fun x => (B x).val.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨⋃ x ∈ (A : Set W), S x, A.finite_toSet.biUnion (fun x _ => hs x), ?_⟩
  intro s h hp
  let I := inverseSectionIdeal s hl
  let i := I.subschemeι
  let _ : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  let _ : CompactSpace ↥I.subscheme := QuasiCompact.compactSpace_of_compactSpace i
  let _ : AlgebraicGeometry.IsNoetherian I.subscheme := ⟨⟩
  apply integral_of_prime_chart i U
  · rw [show i.ker = I from I.ker_subschemeι]
    exact hp
  intro x
  obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hA (Set.mem_univ x))
  refine ⟨B y, r y, hyx, hv y, ?_⟩
  rw [show i.ker = I from I.ker_subschemeι]
  exact he y s (fun z hz => h z (Set.mem_biUnion hy hz))

end WP.NefFoundations
