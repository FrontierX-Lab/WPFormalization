import Papers.WP.Proof.External.Classical.ActualMixedCoordinateChains
import Papers.WP.Proof.External.Classical.ActualMixedPointRestriction

/-! Every fixed mixed inverse twist restricts onto integral closed subschemes
in high degrees. Its positive twists also have finite section spaces there. -/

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


variable {L M : W.Modules} {d : ℕ}

def FiniteSection (q : W ⟶ Spec (CommRingCat.of K)) (P : W.Modules)
    (n : ℕ) (F : W.Modules) : Prop :=
  Module.Finite K (globalSpace q ((powerStep P n).obj F))

variable {n : ℕ}

theorem FiniteSection.iso (h : FiniteSection q P n F) (e : F ≅ G) : FiniteSection q P n G :=
  finite_isomorphic ((powerStep P n).mapIso e) h

theorem FiniteSection.kernel (h : FiniteSection q P n F) (hp : HasUnitFrames P)
    (hs : RestrictionSequence H F G) : FiniteSection q P n H := by
  obtain ⟨f, g, z, hz⟩ := hs
  let _ := kernel_mono_power hp f g z hz n
  let _ := (show Module.Finite K (globalSpace q ((powerStep P n).obj F)) from h)
  exact Module.Finite.of_injective _ (global_injective q ((powerStep P n).map f))

variable [IsIntegral T] [IsProper q] (t : T ⟶ W) [IsClosedImmersion t]

theorem FiniteSection.step {D : W.Modules} (hp : HasUnitFrames P)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) (hd : HasSectionCover D)
    (b c : ℕ) (h : FiniteSection q P n ((grid L M b c).obj (directUnit t))) :
    FiniteSection q P n ((grid L M b c).obj ((lineStep D).obj (directUnit t))) := by
  have hf := hd.pullback t
  obtain ⟨R, i, hi, ⟨e⟩, _⟩ :=
    exists_divisor_off_point (q := t ≫ q) hf.frames hf.generated (genericPoint T)
  have hs := grid_sequence hl hm b c (image_sequence t (closed_ideal_sequence i))
  exact (h.kernel hp hs).iso ((grid L M b c).mapIso (ideal_step hd.frames e).some)

theorem finite_section_grid (hp : HasUnitFrames P)
    (hl : HasSectionCover L) (hm : HasSectionCover M)
    (h : FiniteSection q P n (directUnit t)) (b c : ℕ) :
    FiniteSection q P n ((grid L M b c).obj (directUnit t)) := by
  induction b with
  | zero =>
    induction c with
    | zero => exact h
    | succ c ih => exact ih.step t hp hl.frames hm.frames hm 0 c
  | succ b ih =>
    exact (ih.step t hp hl.frames hm.frames hl b c).iso (grid_stepX L M (directUnit t) b c).some

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsIntegral W]

theorem integral_grid_onto (hp : HasUnitFrames P) (hg : HasGeneratedCharts q (lineDual P))
    (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (ht : topologicalKrullDim T ≤ ↑d) (b c : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, Function.Surjective (nativeMap q ((powerStep P k).map
      ((grid L M b c).map (WP.Geometry.SectionConormal.evaluation t))) 0) := by
  obtain ⟨ι, hi, p, h⟩ := finite_coordinates_grid t hl.cover hm.cover
    (finite_coordinates_integral t hp hg ht) b c
  have hd := ((integral_support_closed t).twist M c).twist L b
  exact high_onto_of_charts q hp t _ hd (local_grid_lifts hl hm hp hg t b c) p h

end GradedSections
end WP.NefFoundations
