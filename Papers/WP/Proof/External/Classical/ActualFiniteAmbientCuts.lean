import Papers.WP.Proof.External.Classical.ActualHilbertOrigin

/-! One finite triangular table on the ambient scheme suffices per row.
Neither cohomological conditions nor degree data on subschemes are inputs. -/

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

theorem AmbientVanish.slice (h : AmbientVanish q P L M n d) (hp : HasUnitFrames P)
    (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hf : Module.Finite K (globalSpace q ((powerStep P n).obj (unit W))))
    {μ : ℕ → ℝ} {r : ℝ} {k : ℕ}
    (hc : ∀ i, i ≤ d → diff (ranks q P L M n) (d - i) i = r * μ i)
    (hr : r ≠ 0) (hW : topologicalKrullDim W ≤ ↑d)
    (hk : 1 ≤ k) (hd : k < d) (hz : μ k ≠ 0) :
    ScaledInterpolatingCartierSlice K μ k := by
  have hw := h.window hp hl.cover hm.cover hf
  apply hw.scale hp hl.cover.frames hm.cover.frames hk hd _ hr hc
  apply hw.mixed_slice hp hl hm hW (by omega)
  rw [show d - (k + 1) + 1 = d - k by omega, show k - 1 + 1 = k by omega, hc k hd.le]
  exact mul_ne_zero hr hz

theorem cofinal_ambient_cuts {I : A →ₗ[ℝ] ℝ} {x y : A} (hW : topologicalKrullDim W ≤ ↑d)
    (ht : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ (P L M : W.Modules) (n : ℕ) (r : ℝ),
      HasUnitFrames P ∧ HasGeneratedCharts q L ∧ HasGeneratedCharts q M ∧
      Module.Finite K (globalSpace q ((powerStep P n).obj (unit W))) ∧
      AmbientVanish q P L M n d ∧ r ≠ 0 ∧
      ∀ i, i ≤ d → diff (ranks q P L M n) (d - i) i =
        r * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  intro N
  obtain ⟨m, hn, P, L, M, n, r, hp, hl, hm, hf, hv, hr, hc⟩ := ht N
  exact ⟨m, hn, fun _ hk hd hz => hv.slice hp hl hm hf hc hr hW hk hd hz⟩

end Bivariate
end WP.NefFoundations
