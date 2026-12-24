import Papers.WP.Proof.External.Classical.ActualInteriorRayVolume

/-! Both pure positivity requirements are removed. The sample directions
are fixed before choosing either of the cofinal interior axes. -/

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
    {L M : W.Modules} {u k d n : ℕ} {a : ℝ}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)

def InteriorCuts (K : Type) [Field K] (I : B →ₗ[ℝ] ℝ) (x y : B) (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    let z := x + (n : ℝ) • y
    ∀ U : ℕ, ∃ m : ℕ, U ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + z) ^ (d - k) * z ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + z) ^ (d - i) * z ^ i)) k

include hl hm in
theorem interior_cuts
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hw : topologicalKrullDim W ≤ ↑d) {v : Fin (d + 1) → ℕ} (hv : Function.Injective v)
    (hp : ∀ j, 0 < v j) (ha : a ≠ 0) (h : ∀ j, RayVolume q L M I x y a d (v j))
    (hc : ∀ j, ∃ k : ℕ, 0 < k ∧ HasGeneratedCharts q (ray L M (v j) k))
    (g : CofinalGeneration q L M) (f : CofinalGeneration q M L) :
    InteriorCuts K I x y d := by
  intro N
  obtain ⟨n, s, hn, hs, hs'⟩ := f (N + 1)
  have hn' : 0 < n := by omega
  refine ⟨n, by omega, cofinal_of_volume hl (hm.pencil hl n 1 1) hw
    (reindex_injective hv hp hn') ha (fun j => RayVolume.interior hl hm (h j) hn' (hp j)) ?_
    (interior_power hl hm hs hs') (CofinalGeneration.interior hl hm g hn')⟩
  intro j
  obtain ⟨k, hk, h₁⟩ := hc j
  exact ⟨k, hk, interior_generated hl hm hn' (hp j) h₁⟩


end GradedSections
end WP.NefFoundations
