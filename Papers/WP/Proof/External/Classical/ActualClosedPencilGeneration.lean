import Papers.WP.Proof.External.Classical.ActualPositivePowersOfGeneratedChart

/-! Ambient sections verify the two generation hypotheses on every closed surface. -/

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

/-- A section frame cover supplies unit frames. -/
theorem HasSectionCover.frames (h : HasSectionCover L) : HasUnitFrames L := by
  intro x
  obtain ⟨V, hx, _, d, _⟩ := h x
  exact ⟨V, hx, ⟨d⟩⟩

theorem HasSectionCover.pullback (h : HasSectionCover L) :
    HasSectionCover ((Scheme.Modules.pullback t).obj L) := by
  intro x
  obtain ⟨V, hx, hV⟩ := h (t x)
  exact ⟨_, hx, hV.pullback t⟩

/-- Pointwise generation follows by restricting to an affine neighborhood. -/
theorem HasSectionCover.generated (h : HasSectionCover L) : DualGenerated L := by
  intro x
  obtain ⟨V, hx, hV⟩ := h x
  obtain ⟨B, hb, hy, hz⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨s, d, hs⟩ := hV.restrict (show B ≤ V from hz)
  let E := actualOpenFrameSections d le_rfl
  refine ⟨s, ⟨B, hb⟩, hy, E.symm 1, ?_⟩
  have e : Scheme.Modules.Hom.app s B (E.symm 1) = (1 : Γ(W, B)) := by
    change (s.over B).val.app (op (Over.mk (𝟙 B))) (E.symm 1) = _
    rw [hs]
    exact E.apply_symm_apply _
  change W.evaluation B x hy (Scheme.Modules.Hom.app s B (E.symm 1)) ≠ 0
  rw [e, map_one]
  exact one_ne_zero

/-- The local coordinate condition for a fixed ambient inverse line. -/
def HasGeneratedCharts (q : W ⟶ Spec (CommRingCat.of K)) (L : W.Modules) : Prop :=
  ∀ x : W, ∃ V : W.Opens, x ∈ V ∧ GeneratedInverseChart q L V

theorem HasGeneratedCharts.cover (h : HasGeneratedCharts q L) : HasSectionCover L := by
  intro x
  obtain ⟨V, hx, _, s, d, hs, _⟩ := h x
  exact ⟨V, hx, s, d, hs⟩

/-- The second member of the one-parameter pencil is a pure positive power.
The same chart works on every closed slice and at every positive exponent. -/
theorem HasGeneratedCharts.on_closed_pure_power [IsClosedImmersion t]
    {M : W.Modules} (h : HasGeneratedCharts q M) (L : W.Modules) {n : ℕ} (hn : 0 < n) :
    HasGeneratedCharts (t ≫ q) ((Scheme.Modules.pullback t).obj
      (pencilInverseLine L M 0 1 n)) := by
  intro x
  obtain ⟨V, hx, hv⟩ := h (t x)
  unfold pencilInverseLine
  rw [Nat.mul_zero, Nat.mul_one]
  exact ⟨t ⁻¹ᵁ V, hx, (hv.positive h.cover.frames hn).restrict t⟩

end WP.NefFoundations
