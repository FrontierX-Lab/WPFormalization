import Papers.WP.Proof.External.Classical.ActualCommonPositiveMultiples

/-! Cofinal scaled cuts from positive mixed classes alone. In particular
the boundary class on the first ray need not be globally generated. -/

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

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

variable {J : CartierPairing A q} {C : InverseLineClasses J}
  {x y : A} {I : A →ₗ[ℝ] ℝ} {r : ℝ}
  [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]

theorem HasGeneratedMultiple.scaled_slice (hx : HasGeneratedMultiple C x)
    (hy : HasGeneratedMultiple C y)
    (hr : J.integral (𝟙 W) = r • I) (hr' : r ≠ 0)
    {d k : ℕ} (hW : topologicalKrullDim W ≤ ↑d) (hk : 1 ≤ k) (hd : k < d)
    (hz : I (x ^ (d - k) * y ^ k) ≠ 0) :
    ScaledInterpolatingCartierSlice K (fun i => I (x ^ (d - i) * y ^ i)) k := by
  obtain ⟨n, D, F, hn, hd', hf, hD, hF⟩ := hx.synchronize hy
  have h₁ : J.represents D (C.classOf D) := C.restrict hd'.cover.frames
  have h₂ : J.represents F (C.classOf F) := C.restrict hf.cover.frames
  rw [hD] at h₁
  rw [hF] at h₂
  exact scaled_slice_of_generated_systems hd' hf h₁ h₂ C.represents_zero
    (Nat.cast_ne_zero.mpr hn.ne') hr hr' hW hk hd hz

/-- The full one-parameter test. Only y and a cofinal set of the mixed
classes m x + y need generated positive multiples. No line data for x alone
and no synchronized family of auxiliary exponents is required. -/
theorem cofinal_cuts_of_mixed_positivity (hy : HasGeneratedMultiple C y)
    (hm : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ HasGeneratedMultiple C ((m : ℝ) • x + y))
    (hr : J.integral (𝟙 W) = r • I) (hr' : r ≠ 0)
    {d : ℕ} (hW : topologicalKrullDim W ≤ ↑d) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  intro N
  obtain ⟨m, hn, hx⟩ := hm N
  exact ⟨m, hn, fun _ hk hd hz => hx.scaled_slice hy hr hr' hW hk hd hz⟩

end WP.NefFoundations
