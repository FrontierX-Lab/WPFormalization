import Papers.WP.Proof.External.Classical.ActualGeneratedRayRestrictions

/-! All cofinal tests use only the restrictions of the two mixed rays. -/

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

variable {J : CartierPairing A q} {x y : A} {I : A →ₗ[ℝ] ℝ} {r : ℝ}

/-- It is enough to control all sufficiently large powers of a single
positive multiple. -/
theorem GeneratedRay.of_eventual {a : ℕ} (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in Filter.atTop, ∃ L : W.Modules, HasGeneratedCharts q L ∧
      J.represents L (((n * a : ℕ) : ℝ) • x)) : GeneratedRay J x := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨(N + 1) * a, Nat.mul_pos (Nat.succ_pos _) ha, fun n hn => ?_⟩
  rw [← Nat.mul_assoc]
  exact hN _ ((Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hn))

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]

/-- Two ray restrictions replace a global class map and give all tests for
the indicated pair of classes. -/
theorem GeneratedRay.scaled_slice (hx : GeneratedRay J x) (hy : GeneratedRay J y)
    (hr : J.integral (𝟙 W) = r • I) (hr' : r ≠ 0)
    {d k : ℕ} (hW : topologicalKrullDim W ≤ ↑d) (hk : 1 ≤ k) (hd : k < d)
    (hz : I (x ^ (d - k) * y ^ k) ≠ 0) :
    ScaledInterpolatingCartierSlice K (fun i => I (x ^ (d - i) * y ^ i)) k := by
  obtain ⟨n, D, F, hn, hd', hf, hD, hF⟩ := hx.synchronize hy
  exact scaled_slice_of_generated_systems hd' hf hD hF hy.trivial
    (Nat.cast_ne_zero.mpr hn.ne') hr hr' hW hk hd hz

theorem cofinal_cuts_of_ray_restrictions (hy : GeneratedRay J y)
    (hm : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ GeneratedRay J ((m : ℝ) • x + y))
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
