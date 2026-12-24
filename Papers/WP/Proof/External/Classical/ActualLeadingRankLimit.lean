import Papers.WP.Proof.External.Classical.ActualBackwardRankDifferences

/-! A constant d-th difference determines the leading asymptotic with
no bound on the initial terms, including dimension zero. -/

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
open scoped Topology

theorem constant_of_back {f : ℕ → ℝ} (h : ∀ᶠ n : ℕ in atTop, back f n = 0) :
    ∃ c, ∀ᶠ n : ℕ in atTop, f n = c := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp h
  refine ⟨f N, eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hN
  induction n, hN using Nat.le_induction with
  | base => rfl
  | succ n hle ih => exact (sub_eq_zero.mp (hn (n + 1) (by omega))).trans ih

theorem limit_of_back {f : ℕ → ℝ} {d : ℕ} {c : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, back^[d] f n = c) :
    Tendsto (fun n => f n / (n : ℝ) ^ d) atTop (𝓝 (c / d.factorial)) := by
  induction d generalizing f c with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one]
    exact tendsto_const_nhds.congr' (h.mono fun _ e => e.symm)
  | succ d ih =>
    let a := c / ((d + 1).factorial : ℝ)
    let g := f - fun n : ℕ => a * (n : ℝ) ^ (d + 1)
    have hz : ∀ᶠ n : ℕ in atTop, back (back^[d] g) n = 0 := by
      filter_upwards [h, back_monomial a (d + 1)] with n he ht
      have ha : ((d + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      unfold g
      rw [← Function.iterate_succ_apply' back d, back_sub, he, ht]
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ ha).symm
    obtain ⟨b, hb⟩ := constant_of_back hz
    have ht := (ih hb).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hu := ht.add_const a
    rw [zero_add] at hu
    apply hu.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [g, Pi.sub_apply, pow_succ]
    field_simp
    ring


end GradedSections
end WP.NefFoundations
