import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetJoinedBridge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeTest
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkedLine

/-! Transformation of the regular conormal coefficient over the actual three comparisons. -/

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

def model (H : DropSystem g n) (Q : Pieces Z e) (i : Index Z) : Drop (Q.family i).family := by
  let _ := reduced_piece Q i
  exact H.obj (Q.family i)

def coefficient (i : Index Z) (t : Fin n) : Γ((F i).chart.W, ⊤) :=
  unitCoefficient (jet (model H Q i) (F i).chart.span t
    ((Q i).frames t.succ) ((P (F.onIndex i)).frames t))

def density (i : Index Z) (t : Fin n) (x : Model e) : ℂ :=
  complexPointEval ((F i).point x) (F.coefficient i t)

theorem analytic_density (i : Index Z) (t : Fin n) :
    AnalyticOnNhd ℂ (F.density i t) (Q i).coordinates.domain :=
  fun x hx => (show RegularNear _ x from (F i).regular x hx).self_of_nhds (F.coefficient i t)

set_option maxHeartbeats 2500000 in
-- Compare on the test scheme of a genuine projected germ, before evaluating at its center.
theorem ComparisonGerm.coefficient {a : Arrow S} {x : Model e} (G : F.ComparisonGerm R a x)
    (t : Fin n) :
    G.route.v.appTop (F.coefficient a.i t) *
      G.route.u.appTop (markedCotangentTransition (S a.i a.j).span.onCartesianFamilies
        t.succ ((Q a.i).frames t.succ) ((Q a.j).frames t.succ)).val =
    G.v.appTop (markedCotangentTransition (F.pair R a).span.onCartesianFamilies
        t ((P (F.onIndex a.i)).frames t) ((P (F.onIndex a.j)).frames t)).val *
      G.route.w.appTop (F.coefficient a.j t) := by
  let C := changed (H := H) S a.i a.j
  obtain ⟨h₁,h₂⟩ := G.route.chart.angles t
  rw [C.left] at h₁
  rw [C.right] at h₂
  refine test (model H Q a.i) (model H Q a.j) (S a.i a.j).span (F a.i).chart.span
    (F a.j).chart.span (F.pair R a).span G.route.u G.route.v G.route.w G.v t
    ((Q a.i).frames t.succ) ((Q a.j).frames t.succ)
    ((P (F.onIndex a.i)).frames t) ((P (F.onIndex a.j)).frames t)
    h₁ h₂ (G.factors.1.trans G.route.chart.left) (G.factors.2.1.trans G.route.chart.right) ?_
  intro U f π hf
  obtain ⟨l,p,b,hl,hp,hb,ha,hc,hd,he⟩ := G.route.chart.bridge t G.factors
    (f ≫ C.c) π (by rw [Category.assoc,C.projection,hf])
  refine ⟨l,p,b,hl,hp,hb,?_,?_,hd,he⟩
  · rw [ha,Category.assoc,C.first,← Category.assoc]
    rfl
  rw [hc,Category.assoc,C.second,← Category.assoc]
  rfl

end Projection


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
