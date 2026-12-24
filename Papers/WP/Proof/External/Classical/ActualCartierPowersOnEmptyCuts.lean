import Papers.WP.Proof.External.Classical.ActualAllPositivePencilPowers

/-! For powers of the single class, the empty cut normalization follows
from finite length alone. No equation for a second representative is needed. -/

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

variable {B : Type} [CommRing B] [Algebra ℝ B] {x : B} {J : CartierPairing B q}
    {L : W.Modules} {t : T ⟶ W} {R S : Scheme.{0}} {d : ℕ}

theorem empty_power [IsProper q] (hx : J.represents L x) (t : T ⟶ W)
    [IsClosedImmersion t] [IsEmpty T] (m : ℕ) : J.integral t (x ^ m) = 0 := by
  induction m with
  | zero =>
    let _ : IsFinite (t ≫ q) := actualProperZeroDimensional_isFinite _
      (topologicalKrullDim_zero_of_discreteTopology T)
    let C : SurfacePointCut q := ⟨T, t, inferInstance, inferInstance⟩
    let _ : Subsingleton C.functions := inferInstanceAs (Subsingleton Γ(T, ⊤))
    rw [pow_zero, J.unit]
    change (C.rank : ℝ) = 0
    rw [← C.functions_finite_rank.2, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  | succ m ih =>
    have h := hx t (𝟙 T) (cartier_empty _) ⟨empty_module_iso _ _⟩ (x ^ m)
    rw [Category.id_comp] at h
    rw [pow_succ', ← h, ih]


end GradedSections
end WP.NefFoundations
