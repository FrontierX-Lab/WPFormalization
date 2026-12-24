import Papers.WP.Proof.External.Classical.ActualPositiveMultipleFiniteness

/-! The complete two-line criterion uses neither a positivity assumption
on any mixed degree nor an input about the finiteness of global sections. -/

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

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {I : A →ₗ[ℝ] ℝ} {x y z : A} {a : ℝ} {J : ℕ → A →ₗ[ℝ] ℝ}


variable [IsProper q] [IsIntegral W] [CharZero K] [IsAlgClosed K] [Uncountable K]

theorem DualHilbert.cofinal_of_generated (u : DualHilbert q L M J x y d)
    (ht : J d = a • I) (ha : a ≠ 0)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hW : topologicalKrullDim W ≤ ↑d)
    (g : GeneratedPower q M)
    (hg : ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧ HasGeneratedCharts q (ray L M m s)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  apply cofinal_ambient_cuts (q := q) hW
  intro N
  have h := u.primitive hm
  have hv := u.vanish hm
  obtain ⟨m, hn, s, hs, h₁, h₂⟩ := synchronize_rays hl hm g hg N
  have hc : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (d + 1),
      diff (ranks q (lineDual M) (ray L M m s) (ray L M 0 s) n) (d - i) i =
        (((d.factorial : ℝ) * a) * (s : ℝ) ^ d) * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    rw [Finset.mem_range] at hi
    exact h.ray_difference ht hl hm m s i (by omega)
  obtain ⟨n, ⟨hnv, hnc⟩, hf⟩ := g.finite_origin hm hW ((hv.ray_vanish hl hm m s).and hc)
  have hnz : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  exact ⟨m, hn, _, _, _, n, _, hm.dual, h₁, h₂, hf, hnv,
    mul_ne_zero (mul_ne_zero hnz ha) (pow_ne_zero d hs'),
    fun i hi => hnc i (Finset.mem_range.mpr (by omega))⟩

end Bivariate
end WP.NefFoundations
