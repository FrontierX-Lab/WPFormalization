import Papers.WP.Proof.External.Classical.ActualInverseTensorContraction

/-! Global sections trivializing a line on opens persist through powers and products. -/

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

/-- A frame induced by an actual global section of the dual line. -/
def HasSectionFrame (L : W.Modules) (U : W.Opens) : Prop :=
  ∃ (s : L ⟶ unit W) (e : L.over U ≅ (unit W).over U), s.over U = e.hom

/-- Such sections are available in a neighborhood of every point. -/
def HasSectionCover (L : W.Modules) : Prop :=
  ∀ x : W, ∃ U : W.Opens, x ∈ U ∧ HasSectionFrame L U

theorem HasSectionFrame.restrict (h : HasSectionFrame L U) {V : W.Opens} (hv : V ≤ U) :
    HasSectionFrame L V := by
  obtain ⟨s, e, hs⟩ := h
  refine ⟨s, restrictedFrame W L e hv, ?_⟩
  rw [← restrict_over W s hv, hs]
  rfl

theorem HasSectionFrame.pullback (h : HasSectionFrame L U) :
    HasSectionFrame ((Scheme.Modules.pullback t).obj L) (t ⁻¹ᵁ U) := by
  obtain ⟨s, e, hs⟩ := h
  exact ⟨pullInverseSection t s, pulledFrame W L e t, pullInverseSection_frame t s e hs⟩

theorem HasSectionFrame.tensor {M : W.Modules} (h : HasSectionFrame L U)
    (g : HasSectionFrame M U) : HasSectionFrame ((lineStep L).obj M) U := by
  obtain ⟨s, e, hs⟩ := h
  obtain ⟨p, d, hp⟩ := g
  let f := overHomFrameIso W (lineDual L) M (overHomFrameIso W L (unit W) e)
  refine ⟨sectionContraction s M ≫ p, f ≪≫ d, ?_⟩
  change (sectionContraction s M).over U ≫ p.over U = f.hom ≫ d.hom
  rw [sectionContraction_frame s e M hs, hp]

/-- The two sections need not induce the same chart. -/
theorem HasSectionCover.tensor {M : W.Modules} (h : HasSectionCover L)
    (g : HasSectionCover M) : HasSectionCover ((lineStep L).obj M) := by
  intro x
  obtain ⟨V, hv, f⟩ := h x
  obtain ⟨Z, hz, a⟩ := g x
  exact ⟨V ⊓ Z, ⟨hv, hz⟩, (f.restrict inf_le_left).tensor (a.restrict inf_le_right)⟩

theorem HasSectionCover.iterate {M : W.Modules} (h : HasSectionCover L)
    (g : HasSectionCover M) (n : ℕ) : HasSectionCover ((powerStep L n).obj M) := by
  induction n generalizing M with
  | zero => exact g
  | succ n ih => exact ih (h.tensor g)

theorem HasSectionCover.pencil {M : W.Modules} (h : HasSectionCover L)
    (g : HasSectionCover M) (i j n : ℕ) : HasSectionCover (pencilInverseLine L M i j n) := by
  have a : HasSectionCover (unit W) :=
    fun x => ⟨⊤, Opens.mem_top x, 𝟙 _, Iso.refl _, rfl⟩
  exact h.iterate (g.iterate a (n * j)) (n * i)

end WP.NefFoundations
