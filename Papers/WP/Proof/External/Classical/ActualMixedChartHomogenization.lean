import Papers.WP.Proof.External.Classical.ActualHomogeneousChartKernel

/-! Homogenize every fixed mixed twist on a chart by taking kernels
of divisors meeting that chart. -/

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


variable {L M : W.Modules} [CharZero K] [IsAlgClosed K] [Uncountable K]
    [IsIntegral W] [IsProper q]

theorem detected_grid_step (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    {D : W.Modules} (hd : HasGeneratedCharts q D) (U : W.Opens) [Nonempty U]
    (b c : ℕ) :
    ∃ G : W.Modules, Detects U G ∧
      RestrictionSequence ((grid L M b c).obj ((lineStep D).obj (unit W)))
        ((grid L M b c).obj (unit W)) G := by
  obtain ⟨T, t, ht, ⟨e⟩, hv⟩ := detected_divisor hd U
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hd.cover.frames.affine_cover
  let a : (lineStep D).obj (unit W) ≅ ideal t := (lineDoubleDualIso D O u ho).symm ≪≫ e
  have hs := closed_divisor_short t
  obtain ⟨z, hz⟩ := precompose_short _ _ _ hs a rfl
  exact ⟨_, (hv.twist M c).twist L b, grid_sequence hl hm b c ⟨_, _, z, hz⟩⟩

theorem homogeneous_grid (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hp : HasUnitFrames P) {e : (lineDual P).over U ≅ (unit W).over U} [Nonempty U]
    (h : ChartFull q e (unit W)) (b c : ℕ) :
    ChartFull q e ((grid L M b c).obj (unit W)) := by
  have hL := hl.cover.frames
  have hM := hm.cover.frames
  induction b with
  | zero =>
    induction c with
    | zero => exact h
    | succ c ih =>
      obtain ⟨G, hd, hs⟩ := detected_grid_step hL hM hm U 0 c
      exact ih.kernel hp hs hd
  | succ b ih =>
    obtain ⟨G, hd, hs⟩ := detected_grid_step hL hM hl U b c
    exact (ih.kernel hp hs hd).iso (grid_stepX L M (unit W) b c).some.symm

theorem local_grid_lifts (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hp : HasUnitFrames P) (hg : HasGeneratedCharts q (lineDual P))
    (t : T ⟶ W) [IsClosedImmersion t] (b c : ℕ) :
    LocalSectionLifts t P ((grid L M b c).map (WP.Geometry.SectionConormal.evaluation t)) := by
  intro x
  obtain ⟨V, hx, hv, s, e, hs, h⟩ := hg (t x)
  let _ : Nonempty V := ⟨⟨t x, hx⟩⟩
  have h₁ := chart_full_unit q e s hs (generated_lift_chart e s hs h)
  exact ⟨V, hx, s, e, hs, (homogeneous_grid hl hm hp h₁ b c).local_lifts _
    (affine_grid_onto hl.cover.frames hm.cover.frames hv t b c)⟩

end GradedSections
end WP.NefFoundations
