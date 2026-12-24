import Papers.WP.Proof.External.Classical.ActualMixedChartHomogenization

/-! A fixed grid of inverse twists embeds into its untwisted structure module
on an integral support, so finite coordinates suffice there as well. -/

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


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable {L M : W.Modules} {hp : HasUnitFrames P}

theorem kernel_mono_power {F G H : W.Modules} (hf : HasUnitFrames P) (f : H ⟶ F)
    (g : F ⟶ G) (z : f ≫ g = 0) (hz : (ShortComplex.mk f g z).ShortExact)
    (n : ℕ) : Mono ((powerStep P n).map f) := by
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hf.affine_cover
  exact (powerStep_shortExact P O ho u n (ShortComplex.mk f g z) hz).mono_f

theorem section_kernel_chain (hP : HasUnitFrames P) (p : ι → (lineDual P ⟶ unit W))
    (f : H ⟶ F) (hm : ∀ n : ℕ, Mono ((powerStep P n).map f))
    (hc : (sectionSystem q hP p F).ChainCondition) :
    (sectionSystem q hP p H).ChainCondition := by
  apply (sectionComparison q hP p f).reflect_chain _ hc
  intro n
  let _ := hm n
  exact global_injective q ((powerStep P n).map f)

theorem FiniteCoordinates.kernel (h : FiniteCoordinates q hp F)
    (hs : RestrictionSequence H F G) : FiniteCoordinates q hp H := by
  obtain ⟨ι, hi, p, hc⟩ := h
  obtain ⟨f, g, z, hz⟩ := hs
  exact ⟨ι, hi, p, section_kernel_chain hp p f (kernel_mono_power hp f g z hz) hc⟩

variable [IsIntegral T] [IsProper q] (t : T ⟶ W) [IsClosedImmersion t]

theorem FiniteCoordinates.step {D : W.Modules}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) (hd : HasSectionCover D)
    (b c : ℕ) (h : FiniteCoordinates q hp ((grid L M b c).obj (directUnit t))) :
    FiniteCoordinates q hp ((grid L M b c).obj ((lineStep D).obj (directUnit t))) := by
  have hf := hd.pullback t
  obtain ⟨R, i, hi, ⟨e⟩, _⟩ :=
    exists_divisor_off_point (q := t ≫ q) hf.frames hf.generated (genericPoint T)
  have hs := grid_sequence hl hm b c (image_sequence t (closed_ideal_sequence i))
  exact (h.kernel hs).iso ((grid L M b c).mapIso (ideal_step hd.frames e).some.symm)

theorem finite_coordinates_grid (hl : HasSectionCover L) (hm : HasSectionCover M)
    (h : FiniteCoordinates q hp (directUnit t)) (b c : ℕ) :
    FiniteCoordinates q hp ((grid L M b c).obj (directUnit t)) := by
  induction b with
  | zero =>
    induction c with
    | zero => exact h
    | succ c ih => exact ih.step t hl.frames hm.frames hm 0 c
  | succ b ih =>
    exact (ih.step t hl.frames hm.frames hl b c).iso (grid_stepX L M (directUnit t) b c).some.symm

end GradedSections
end WP.NefFoundations
