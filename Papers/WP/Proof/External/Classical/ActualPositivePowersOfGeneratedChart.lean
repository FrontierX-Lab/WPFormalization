import Papers.WP.Proof.External.Classical.ActualInverseSectionFrames

/-! Section ratios on an affine chart pass to all positive tensor powers. -/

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

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {T : Scheme.{0}} (t : T ⟶ W) {U : W.Opens}

variable {M : W.Modules}

/-- An arrow invertible over the chart lifts every original ratio by precomposition. -/
theorem GeneratedInverseChart.precompose (h : GeneratedInverseChart q M U)
    (s : L ⟶ M) (e : L.over U ≅ M.over U) (hs : s.over U = e.hom) :
    GeneratedInverseChart q L U := by
  obtain ⟨hu, p, d, hp, hg⟩ := h
  refine ⟨hu, s ≫ p, e ≪≫ d, ?_, ?_⟩
  · change s.over U ≫ p.over U = e.hom ≫ d.hom
    rw [hs, hp]
  let _ := (affineGroundConstants q U).hom.toAlgebra
  apply top_unique
  rw [← hg]
  apply Algebra.adjoin_mono
  rintro _ ⟨y, rfl⟩
  refine ⟨s ≫ y, ?_⟩
  change unitSectionEquiv W (unit W) U ((d.inv ≫ e.inv) ≫ s.over U ≫ y.over U) = _
  rw [hs, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem GeneratedInverseChart.tensor (h : GeneratedInverseChart q M U)
    (g : HasSectionFrame L U) : GeneratedInverseChart q ((lineStep L).obj M) U := by
  obtain ⟨s, e, hs⟩ := g
  exact h.precompose (sectionContraction s M) _ (sectionContraction_frame s e M hs)

theorem GeneratedInverseChart.iterate (h : GeneratedInverseChart q M U)
    (g : HasSectionFrame L U) (n : ℕ) :
    GeneratedInverseChart q ((powerStep L n).obj M) U := by
  induction n generalizing M with
  | zero => exact h
  | succ n ih => exact ih (h.tensor g)

/-- Positive tensor powers preserve the given affine chart, without an
additional ampleness or projective-normality hypothesis. -/
theorem GeneratedInverseChart.positive (h : GeneratedInverseChart q L U)
    (hl : HasUnitFrames L) {n : ℕ} (hn : 0 < n) :
    GeneratedInverseChart q ((powerStep L n).obj (unit W)) U := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨P, hp, _, ⟨F⟩⟩ := hl.affine_cover
  let d := (lineDoubleDualIso L P F hp).symm
  have e : GeneratedInverseChart q ((lineStep L).obj (unit W)) U :=
    h.precompose d.hom ((SheafOfModules.overFunctor W.ringCatSheaf U).mapIso d) rfl
  obtain ⟨_, p, f, hpf, _⟩ := h
  exact e.iterate (show HasSectionFrame L U from ⟨p, f, hpf⟩) k

end WP.NefFoundations
