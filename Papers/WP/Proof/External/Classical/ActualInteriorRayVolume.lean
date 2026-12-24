import Papers.WP.Proof.External.Classical.ActualInteriorRayGeneration

/-! The leading coefficient scales by n to the dimension, independently
of all auxiliary choices of generated powers. -/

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

theorem reindex_class (x y : B) (hn : 0 < n) (hu : 0 < u) :
    (reindex n u : ℝ) • x + (x + (n : ℝ) • y) = (n : ℝ) • ((u : ℝ) • x + y) := by
  have h : (reindex n u : ℝ) + 1 = n * (u : ℝ) := by exact_mod_cast reindex_succ hn hu
  rw [← add_assoc, smul_add, smul_smul, ← h, add_smul, one_smul]

include hl hm in
theorem RayVolume.interior (h : RayVolume q L M I x y a d u) (hn : 0 < n) (hu : 0 < u) :
    RayVolume q L (ray M L n 1) I x (x + (n : ℝ) • y) a d (reindex n u) := by
  unfold RayVolume
  rw [reindex_class x y hn hu, smul_pow, map_smul, smul_eq_mul,
    ← mul_assoc, mul_comm a ((n : ℝ) ^ d)]
  exact (h.multiple hl hm hn).congr' (Eventually.of_forall fun j =>
    congrArg (fun z : ℝ => z / (j : ℝ) ^ d) (interior_sections hl hm hn hu j).symm)

theorem reindex_injective {v : Fin (d + 1) → ℕ} (hv : Function.Injective v)
    (hp : ∀ j, 0 < v j) (hn : 0 < n) : Function.Injective fun j => reindex n (v j) := by
  intro i j he
  change reindex n (v i) = reindex n (v j) at he
  apply hv
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [← reindex_succ hn (hp i), ← reindex_succ hn (hp j), he]


end GradedSections
end WP.NefFoundations
