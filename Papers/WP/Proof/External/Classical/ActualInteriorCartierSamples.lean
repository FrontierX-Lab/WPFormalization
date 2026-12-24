import Papers.WP.Proof.External.Classical.ActualInteriorDilationScale

/-! Transfer the d+1 pure Cartier samples to either interior cone. -/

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
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hw : topologicalKrullDim W ≤ ↑d)

include hw

theorem sample_of_cartier {J : CartierPairing B q}
    (hk : 0 < k) (hg : HasGeneratedCharts q (ray L M u k))
    (hx : J.represents (ray L M u k) ((k : ℝ) • ((u : ℝ) • x + y)))
    (ht : J.integral (𝟙 W) (((u : ℝ) • x + y) ^ d) = a * I (((u : ℝ) • x + y) ^ d)) :
    PureSample q L M I x y a d u := by
  refine ⟨k, hk, hg, ?_⟩
  rw [intrinsic_of_cartier hg hx hw, smul_pow, map_smul, smul_eq_mul, ht, mul_assoc]

include hl hm

theorem PureSample.interior (h : PureSample q L M I x y a d u) (hn : 0 < n) (hu : 0 < u) :
    PureSample q L (ray M L n 1) I x (x + (n : ℝ) • y) a d (reindex n u) := by
  obtain ⟨k, hk, hg, he⟩ := h
  have h₁ := interior_generated hl hm hn hu hg
  refine ⟨k, hk, h₁, ?_⟩
  rw [degree_dilation hw hn h₁ hg (interior_sections_power hl hm hn hu k),
    reindex_class x y hn hu, smul_pow, map_smul, smul_eq_mul, he]
  ring

theorem interior_pure_cuts {v : Fin (d + 1) → ℕ} (hv : Function.Injective v)
    (hp : ∀ j, 0 < v j) (ha : a ≠ 0) (h : ∀ j, PureSample q L M I x y a d (v j))
    (g : CofinalGeneration q L M) (f : CofinalGeneration q M L) :
    InteriorCuts K I x y d := by
  intro N
  obtain ⟨n, s, hn, hs, hs'⟩ := f (N + 1)
  have hn' : 0 < n := by omega
  exact ⟨n, by omega, cofinal_of_pure hl (hm.pencil hl n 1 1) hw
    (reindex_injective hv hp hn') ha (fun j => PureSample.interior hl hm hw (h j) hn' (hp j))
    (interior_power hl hm hs hs') (CofinalGeneration.interior hl hm g hn')⟩


end GradedSections
end WP.NefFoundations
