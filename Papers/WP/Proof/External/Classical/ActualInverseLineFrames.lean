import Papers.WP.Proof.External.Classical.ActualPencilInverseLineClasses

/-! Invertible inverse modules yield all affine frames, including for the positive line. -/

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

variable {L M : W.Modules}

/-- Restricting an inverse line to a slice preserves its local unit frames. -/
theorem HasUnitFrames.pullback (hl : HasUnitFrames L) {T : Scheme.{0}} (t : T ⟶ W) :
    HasUnitFrames ((Scheme.Modules.pullback t).obj L) := by
  intro x
  obtain ⟨U, hu, ⟨e⟩⟩ := hl (t x)
  exact ⟨t ⁻¹ᵁ U, hu, ⟨pulledFrame W L e t⟩⟩

theorem HasUnitFrames.dual (hl : HasUnitFrames L) : HasUnitFrames (lineDual L) := by
  intro x
  obtain ⟨U, hu, ⟨e⟩⟩ := hl x
  exact ⟨U, hu, ⟨overHomFrameIso W L (unit W) e⟩⟩

/-- Local frames can always be refined to a cover by affine opens. -/
theorem HasUnitFrames.affine_cover (hl : HasUnitFrames L) :
    ∃ (O : W → W.Opens), iSup O = ⊤ ∧ (∀ i, IsAffineOpen (O i)) ∧
      Nonempty (∀ i, L.over (O i) ≅ SheafOfModules.unit (W.ringCatSheaf.over (O i))) := by
  classical
  have h (x : W) : ∃ V : W.Opens, x ∈ V ∧ IsAffineOpen V ∧
      Nonempty (L.over V ≅ SheafOfModules.unit (W.ringCatSheaf.over V)) := by
    obtain ⟨U, hu, ⟨e⟩⟩ := hl x
    obtain ⟨V, hv, hx, hy⟩ := exists_isAffineOpen_mem_and_subset hu
    exact ⟨V, hx, hv, ⟨actualOpenFrame_restrict (show V ≤ U from hy) e⟩⟩
  choose O hx ho hf using h
  exact ⟨O, top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩, ho,
    ⟨fun i => Classical.choice (hf i)⟩⟩

/-- Tensoring with either pure or mixed powers always produces genuine lines. -/
theorem HasUnitFrames.iterate (hl : HasUnitFrames L) (hm : HasUnitFrames M) (n : ℕ) :
    HasUnitFrames ((powerStep L n).obj M) := by
  induction n generalizing M with
  | zero => exact hm
  | succ n ih => exact ih (hl.tensor hm)

theorem HasUnitFrames.pencil (hl : HasUnitFrames L) (hm : HasUnitFrames M) (i j n : ℕ) :
    HasUnitFrames (pencilInverseLine L M i j n) :=
  hl.iterate (hm.iterate (hasUnitFrames_unit W) (n * j)) (n * i)

end WP.NefFoundations
