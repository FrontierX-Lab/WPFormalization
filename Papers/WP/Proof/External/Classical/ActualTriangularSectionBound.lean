import Papers.WP.Proof.External.Classical.ActualTwoTermRestrictionBounds

/-! Vanishing on the shifted ray bounds the surface sections by a triangular sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}
    {A B C : T.Modules}

local notation "H" => actualNativeAffineModuleCohomology q

private theorem zero_middle (s : RestrictionSequence A B C)
    (ha : Subsingleton (H A 0)) (hc : Subsingleton (H C 0)) : Subsingleton (H B 0) := by
  obtain ⟨f, g, w, h⟩ := s
  let S := ShortComplex.mk f g w
  exact (nativeMap_surjective q S h 0 hc).subsingleton

variable (S D : ℕ → T.Modules) {X : SurfacePointCut q}
    (row : ∀ i, RestrictionSequence (S (i + 1)) (S i) (D i))
    (xx : ∀ i, RestrictionSequence (D (i + 1)) (D i) (pointSheaf X))

include row xx in
private theorem vanish_at_ray (n : ℕ) (hd : Subsingleton (H (D n) 0))
    (hs : ∃ k, n ≤ k ∧ Subsingleton (H (S k) 0)) : Subsingleton (H (S n) 0) := by
  have hz (i : ℕ) (hi : n ≤ i) : Subsingleton (H (D i) 0) := by
    induction i, hi using Nat.le_induction with
    | base => exact hd
    | succ i _ ih =>
      obtain ⟨f, g, w, h⟩ := xx i
      exact (nativeMap_injective q (ShortComplex.mk f g w) h).subsingleton
  obtain ⟨k, hk, hk'⟩ := hs
  exact Nat.decreasingInduction
    (motive := fun i _ => n ≤ i → Subsingleton (H (S i) 0))
    (fun i _ ih hi => zero_middle (row i) (ih (Nat.le_succ_of_le hi)) (hz i hi))
    (fun _ => hk') hk le_rfl

private theorem finite_zero (h : Subsingleton (H A 0)) : Module.Finite K (H A 0) :=
  Module.Finite.of_injective (0 : H A 0 →ₗ[K] K) (Function.injective_of_subsingleton _)

include row xx in
/-- Each step away from the vanishing line increases the curve bound by
the actual scheme length of the self-intersection. -/
theorem triangular_section_bound (n : ℕ) (hd : Subsingleton (H (D n) 0))
    (hs : ∃ k, n ≤ k ∧ Subsingleton (H (S k) 0)) :
    2 * (Module.finrank K (H (S 0) 0) : ℝ) ≤ (X.rank : ℝ) * n * (n + 1 : ℝ) := by
  have hf : Module.Finite K (H (pointSheaf X) 0) := by
    let _ := X.functions_finite_rank.1
    exact Module.Finite.equiv (nativePointFunctions X).symm
  have hr : Module.finrank K (H (pointSheaf X) 0) = X.rank :=
    (nativePointFunctions X).finrank_eq.trans X.functions_finite_rank.2
  have hz := vanish_at_ray S D row xx n hd hs
  have h (i : ℕ) (hi : i ≤ n) :
      Module.Finite K (H (D i) 0) ∧ Module.Finite K (H (S i) 0) ∧
      (Module.finrank K (H (D i) 0) : ℝ) ≤ (X.rank : ℝ) * ((n : ℝ) - i) ∧
      2 * (Module.finrank K (H (S i) 0) : ℝ) ≤
        (X.rank : ℝ) * ((n : ℝ) - i) * ((n : ℝ) - i + 1) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      exact ⟨finite_zero hd, finite_zero hz, by simp [Module.finrank_zero_of_subsingleton],
        by simp [Module.finrank_zero_of_subsingleton]⟩
    | of_succ i _ ih =>
      obtain ⟨fd, bd⟩ := (xx i).sections_le ih.1 hf
      obtain ⟨fs, bs⟩ := (row i).sections_le ih.2.1 fd
      rw [hr] at bd
      obtain ⟨_, _, hd', hs'⟩ := ih
      rw [Nat.cast_add, Nat.cast_one] at hd' hs'
      have hi : (Module.finrank K (H (D i) 0) : ℝ) ≤ (X.rank : ℝ) * ((n : ℝ) - i) := by
        linarith only [hd', bd]
      exact ⟨fd, fs, hi, by linarith only [hs', hi, bs]⟩
  simpa only [Nat.cast_zero, sub_zero] using (h 0 (Nat.zero_le n)).2.2.2

end WP.NefFoundations.NativeCuts
