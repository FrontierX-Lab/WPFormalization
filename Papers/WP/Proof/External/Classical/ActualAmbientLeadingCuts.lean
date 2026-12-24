import Papers.WP.Proof.External.Classical.ActualFiniteAmbientCuts

/-! For each direction choose a simultaneous twist in the eventual
vanishing and Hilbert polynomial ranges. Only W occurs in the input. -/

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

variable {t : T ⟶ W} {R : Scheme.{0}} {n : ℕ}


variable [IsProper q] [IsIntegral W] [CharZero K] [IsAlgClosed K] [Uncountable K]

theorem cofinal_ambient_leading {I : A →ₗ[ℝ] ℝ} {x y : A} (hW : topologicalKrullDim W ≤ ↑d)
    (ht : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ (P L M : W.Modules) (a : ℝ),
      HasUnitFrames P ∧ HasGeneratedCharts q L ∧ HasGeneratedCharts q M ∧ a ≠ 0 ∧
      (∀ᶠ n : ℕ in atTop, Module.Finite K (globalSpace q ((powerStep P n).obj (unit W)))) ∧
      (∀ᶠ n : ℕ in atTop, AmbientVanish q P L M n d) ∧
      LeadingHilbert q P L M I ((m : ℝ) • x + y) y d a) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  apply cofinal_ambient_cuts (q := q) hW
  intro N
  obtain ⟨m, hn, P, L, M, a, hp, hl, hm, ha, hf, hv, hc⟩ := ht N
  have he : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (d + 1),
      diff (ranks q P L M n) (d - i) i =
        ((d.factorial : ℝ) * a) * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    rw [Finset.mem_range] at hi
    exact hc.compare i (by omega)
  obtain ⟨n, h₁, h₂, h₃⟩ := (hf.and (hv.and he)).exists
  have hnz : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  exact ⟨m, hn, P, L, M, n, _, hp, hl, hm, h₁, h₂, mul_ne_zero hnz ha,
    fun i hi => h₃ i (Finset.mem_range.mpr (by omega))⟩

end Bivariate
end WP.NefFoundations
