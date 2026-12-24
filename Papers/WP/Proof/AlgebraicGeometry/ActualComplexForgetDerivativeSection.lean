import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexLineRatio

/-! The actual derivative section on the real atlas, including the collision locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Forget.Derivative WP.Geometry.SectionConormal Collision

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) {S : Q.Pairs} (R : P.Pairs)

theorem at_point {V W X U T : Scheme.{0}} (a : Point T) (u : T ⟶ V) (v : T ⟶ W)
    (w : T ⟶ X) (z : T ⟶ U) (p : Γ(V, ⊤)) (q : Γ(W, ⊤)) (r : Γ(X, ⊤)) (s : Γ(U, ⊤))
    (h : u.appTop p * v.appTop q = w.appTop r * z.appTop s) :
    complexPointEval (a ≫ u) p * complexPointEval (a ≫ v) q =
      complexPointEval (a ≫ w) r * complexPointEval (a ≫ z) s := by
  simp only [← complexPointEval_comap,← map_mul,h]

set_option maxHeartbeats 1200000 in
-- Identify the four evaluations through the common comparison point.
theorem ComparisonGerm.value {a : Arrow S} {x : Model e} (G : F.ComparisonGerm R a x)
    (t : Fin n) :
    F.density a.i t x *
      complexPointEval (a.branch.point x)
        (markedCotangentTransition (S a.i a.j).span.onCartesianFamilies
          t.succ ((Q a.i).frames t.succ) ((Q a.j).frames t.succ)).val =
    complexPointEval (G.arrow.branch.point (F.onChart a.i x))
      (markedCotangentTransition (F.pair R a).span.onCartesianFamilies
        t ((P (F.onIndex a.i)).frames t) ((P (F.onIndex a.j)).frames t)).val *
      F.density a.j t (a.branch.change x) := by
  rw [show G.arrow.branch.point (F.onChart a.i x) = G.route.path x ≫ G.v from
    G.arrow.branch.at_center,← G.route.first.self_of_nhds]
  unfold density
  rw [← G.route.second.self_of_nhds,← show G.route.path x ≫ G.route.w =
    (F a.j).point (a.branch.change x) from G.route.third.self_of_nhds]
  exact at_point (G.route.path x) _ _ _ _ _ _ _ _ (G.coefficient F R t)

variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ i, LocallyOfFiniteType (Z i).ground]

abbrev correction (S : Q.Pairs) (t : Fin n) :=
  Collision.ratio (markedLine S t.succ) (F.matches_line R S t).line

set_option maxHeartbeats 1800000 in
-- Read both frame changes on the actual analytic germs underlying the real overlap.
def derivative (S : Q.Pairs) (t : Fin n) : OpenLineSection (F.correction R S t) where
  coord i x := F.density i t (complexify e x)
  smooth i := by
    have ha : ContDiffOn ℝ ∞ (F.density i t) (Q i).coordinates.domain :=
      fun x hx => ((F.analytic_density i t x hx).restrictScalars
        (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
    exact ha.comp (complexify e).contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  transform a x hx := by
    let G := F.markGerm R a ⟨x,hx⟩
    have hn := (F.matches_line R S t).line.nonzero a x hx
    change (markedLine S t.succ).changeFrame a x /
      (F.matches_line R S t).line.changeFrame a x * F.density a.i t (complexify e x) =
        F.density a.j t (complexify e ((complexify e).symm (a.branch.change _)))
    rw [ContinuousLinearEquiv.apply_symm_apply,div_mul_eq_mul_div,div_eq_iff hn,
      mul_comm,mul_comm (F.density a.j t _)]
    change _ = (F.realMap R S).transition (markedLine R t) a x * _
    rw [LocalMap.transition_at _ _ a hx]
    change _ = (markedLine R t).changeFrame G.arrow (F.chartMap a.i x) * _
    rw [ComparisonGerm.frame F R G t (show F.onChart a.i (complexify e x) ∈
      (diagram R).overlap G.arrow from G.arrow.branch.center)]
    rw [markedLine,MarkedComplexCharts.changeFrame_eq _ _ _ _ hx]
    exact ComparisonGerm.value F R G t

end Projection


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
