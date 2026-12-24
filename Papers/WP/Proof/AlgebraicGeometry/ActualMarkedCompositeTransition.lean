import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedCompositeParameter

/-! Determine the true frame coefficient by evaluating both paths over a single parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {B C S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily B g n)
    (f : C ⟶ B) (p : T ⟶ C) (k : Fin n)

local notation "F₁" => cartesianStableFamily F f
local notation "F₂" => cartesianStableFamily F (p ≫ f)
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackComp

variable (u : S ⟶ B) (q : T ⟶ S) (t : T ⟶ B) (h : p ≫ f = t) (e : q ≫ u = t)
    (r : unit C ≅ (P f).obj (markedCotangent F k))
    (s : unit S ≅ (P u).obj (markedCotangent F k))

theorem composite_transition
    (a : cartesianStableFamily (F₁) p ⟶ cartesianStableFamily (cartesianStableFamily F u) q)
    (ha : a ≫ directMap F u q e = directMap F f p h) :
    markedCotangentTransition (F := F₁) (G := cartesianStableFamily F u)
      (p := p) (q := q) a k (r ≪≫ baseChangeIso F f k) (s ≪≫ baseChangeIso F u k) =
    unitIsoCoefficient (pathFrame p f t h r ≪≫ (pathFrame q u t e s).symm) := by
  rw [transition_induced]
  apply congrArg unitIsoCoefficient
  have ht := (cotangent_comp a (directMap F u q e) k).trans
    (congrArg (fun w => stableMarkedCotangent_iso w k) ha)
  refine (cancel_comparison (chartSection F f p k r)
    (chartSection F u q k s) _ _ _ ht).trans ?_
  rw [directFrame,directFrame]
  simp [Iso.trans_assoc]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
