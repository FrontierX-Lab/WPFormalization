import Papers.WP.Proof.External.Classical.ActualCofinalSectionDifferences

/-! Obtain the full cofinal surface input from one mixed Hilbert rank
formula. All twists, ideal steps and finite points use the original scheme. -/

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


open Filter

variable {L M : W.Modules} {d : ℕ} {B : Type} [CommRing B] [Algebra ℝ B]
    {I : B →ₗ[ℝ] ℝ} {x y : B} {a : ℝ} {J : ℕ → B →ₗ[ℝ] ℝ}

/-- Only the dimension equality for the original degree-zero sections. -/
def SectionRanks (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules)
    (J : ℕ → B →ₗ[ℝ] ℝ) (x y : B) (d : ℕ) : Prop :=
  ∀ b : ℕ, ∀ᶠ n : ℕ in atTop,
    hilbert q (lineDual M) ((powerStep L b).obj (unit W)) n =
      ∑ i ∈ Finset.range (d + 1), J i ((n • y - b • x) ^ i)

theorem SectionRanks.polarized (h : SectionRanks q L M J x y d)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) {s : ℕ} (hs : 0 < s) :
    PrimitiveHilbert q (lineDual ((powerStep M s).obj (unit W))) L M J (s • y) x y d := by
  intro b c
  filter_upwards [eventually_multiple (eventually_shift (h b) c) hs] with n hn
  obtain ⟨hc, ht⟩ := hn
  have he : n • (s • y) - b • x - c • y = (n * s - c) • y - b • x := by
    have ha : (n * s) • y = (n * s - c) • y + c • y := by
      rw [← add_smul, Nat.sub_add_cancel hc]
    rw [← mul_smul, ha]
    abel
  have hf : HasUnitFrames ((grid L M b c).obj (unit W)) :=
    hl.iterate (hm.iterate (hasUnitFrames_unit W) c) b
  let e := (dual_power_product hm hf s n).some ≪≫ (dual_grid hm L hc b).some
  rw [he]
  exact (congrArg (Nat.cast : ℕ → ℝ) (globalIso q e).finrank_eq).trans ht

theorem SectionRanks.cofinal_of_generated
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (h : SectionRanks q L M J x y d) (ht : J d = a • I) (ha : a ≠ 0)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hw : topologicalKrullDim W ≤ ↑d) (g : GeneratedPower q M)
    (hg : ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧ HasGeneratedCharts q (ray L M m s)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  obtain ⟨s, hs, h₁⟩ := g
  exact primitive_cofinal_section_cuts (h.polarized hl hm hs) ht ha hl hm hw h₁
    ⟨s, hs, h₁⟩ hg

end GradedSections
end WP.NefFoundations
