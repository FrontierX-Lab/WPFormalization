import Papers.WP.Proof.External.Classical.ActualPureSampleFromVolume

/-! The cofinal surface input from genuine one-dimensional rank limits.
Only d+1 original rays are tested and no lower coefficients enter. -/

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

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {d : ℕ} {a : ℝ}
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hw : topologicalKrullDim W ≤ ↑d)

include hl hm hw

theorem cofinal_of_volume {v : Fin (d + 1) → ℕ} (hv : Function.Injective v)
    (ha : a ≠ 0) (h : ∀ j, RayVolume q L M I x y a d (v j))
    (hc : ∀ j, ∃ k : ℕ, 0 < k ∧ HasGeneratedCharts q (ray L M (v j) k))
    (g : GeneratedPower q M)
    (hg : ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧ HasGeneratedCharts q (ray L M m s)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  refine cofinal_of_pure hl hm hw hv ha ?_ g hg
  intro j
  obtain ⟨k, hk, h₁⟩ := hc j
  exact (h j).sample hl hm hw hk h₁


end GradedSections
end WP.NefFoundations
