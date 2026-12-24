import Papers.WP.Proof.External.Classical.ActualGradedSectionSaturation

/-! Coordinatewise lifting after clearing powers gives surjectivity in
all sufficiently high degrees. The proof uses no higher cohomology. -/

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

namespace System

variable {V U : System K ι}


variable {D : V.Pieces}

theorem Invariant.saturate_iterate (h : V.Invariant D) (r : ℕ) :
    V.Invariant (V.saturate^[r] D) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ih.saturate

theorem Invariant.saturate_mono (h : V.Invariant D) :
    Monotone (fun r : ℕ => V.saturate^[r] D) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [Function.iterate_succ_apply']
  exact (h.saturate_iterate r).le_saturate

theorem ChainCondition.high_full [Finite ι] (hv : V.ChainCondition)
    (h : V.LocallyFull D) (hd : V.Invariant D) :
    ∀ᶠ n : ℕ in Filter.atTop, D n = ⊤ := by
  obtain ⟨r, hr⟩ := hv _ hd.saturate_mono hd.saturate_iterate
  have he : V.saturate^[r] D = ⊤ := by
    apply (h.mono (hd.saturate_mono (Nat.zero_le r))).top_of_fixed (hd.saturate_iterate r)
    rw [← Function.iterate_succ_apply' V.saturate r D]
    exact (hr _ (Nat.le_succ r)).symm
  let E (k : ℕ) : V.Pieces := fun n => (V.saturate^[k - n] D) n
  have hE : Monotone E := fun _ _ hk n => hd.saturate_mono (Nat.sub_le_sub_right hk n) n
  have hst (k : ℕ) : V.Invariant (E k) := by
    intro n i v hv'
    unfold E at hv' ⊢
    by_cases hkn : k ≤ n
    · rw [Nat.sub_eq_zero_of_le hkn] at hv'
      rw [Nat.sub_eq_zero_of_le (by omega)]
      exact hd n i hv'
    · rw [show k - n = k - (n + 1) + 1 by omega, Function.iterate_succ_apply',
        saturate, iInf_apply, Submodule.mem_iInf] at hv'
      exact hv' i
  obtain ⟨B, hB⟩ := hv _ hE hst
  filter_upwards [Filter.eventually_ge_atTop B] with n hn
  have hh : E B n = E (n + r) n := congrFun (hB _ (by omega)) n
  unfold E at hh
  rw [Nat.sub_eq_zero_of_le hn, Nat.add_sub_cancel_left, he] at hh
  exact hh

theorem Comparison.high_onto [Finite ι] (r : Comparison V U) (hu : U.ChainCondition)
    (h : U.LocallyFull (r.image ⊤)) :
    ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective (r.map n) := by
  have hs : V.Invariant ⊤ := fun _ _ _ _ => trivial
  filter_upwards [hu.high_full h (r.invariant_image hs)] with n hn
  intro y
  obtain ⟨x, _, hx⟩ := (show y ∈ r.image ⊤ n by rw [hn]; trivial)
  exact ⟨x, hx⟩

end System
end GradedSections
end WP.NefFoundations
