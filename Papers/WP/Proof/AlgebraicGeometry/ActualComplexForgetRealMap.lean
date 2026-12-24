import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRefinement

/-! The real chart map induced by the actual stable contraction on its overlap refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

/-- The system of contractions with the genus and number of retained marks inferred from
the stable range. -/
def stableSystem {g n : ℕ} (hr : 2 < 2 * g + n) : DropSystem g n :=
  @system g n g n hr

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) {S : Q.Pairs} (R : P.Pairs)

def chartMap (i : Index Z) : RealModel e → RealModel d :=
  (complexify d).symm ∘ F.onChart i ∘ complexify e

def markGerm (a : Arrow S) (x : (realDiagram S).overlap a) :
    F.ComparisonGerm R a (complexify e x.val) :=
  (F.exists_germ R a (complexify e x.val) x.property).some

set_option maxHeartbeats 1300000 in
-- Use the same marked comparison point and its actual regular path on every open restriction.
def realMap (S : Q.Pairs) : LocalMap (realDiagram S) (realDiagram R) where
  onIndex := F.onIndex
  onChart := F.chartMap
  mapsChart i x hx := by
    change complexify d ((complexify d).symm (F.onChart i (complexify e x))) ∈
      (P (F.onIndex i)).coordinates.domain
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact F.mapsChart i hx
  smooth i := by
    have ha : ContDiffOn ℝ ∞ (F.onChart i) (Q i).coordinates.domain :=
      fun x hx => ((F.analytic i x hx).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
    exact (complexify d).symm.contDiff.comp_contDiffOn
      (ha.comp (complexify e).contDiff.contDiffOn (Set.mapsTo_preimage _ _))
  onArrow a x := (F.markGerm R a x).arrow
  source _ _ := rfl
  target _ _ := rfl
  agrees a x y :=
    let G := F.markGerm R a x
    G.arrow.branch.point (F.onChart a.i (complexify e y)) =
      G.route.path (complexify e y) ≫ G.v
  germ a x := by
    let G := F.markGerm R a x
    have ht := (complexify e).continuous.continuousAt (x := x.val)
    filter_upwards [ht.eventually (G.commutes x.property)] with y hy
    refine ⟨?_,?_,hy.2.1⟩
    · change complexify d ((complexify d).symm (F.onChart a.i (complexify e y))) ∈
        G.arrow.branch.change.source
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hy.1
    change (complexify d).symm (G.arrow.branch.change (complexify d ((complexify d).symm
      (F.onChart a.i (complexify e y))))) =
        (complexify d).symm (F.onChart a.j (complexify e ((complexify e).symm
          (a.branch.change (complexify e y)))))
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,hy.2.2]

end Projection

theorem exists_realMap (hr : 2 < 2 * g + n) (Q : Pieces Z e) (P : Pieces Y d)
    (hY : chartAtlas Y) (R : P.Pairs) :
    ∃ s : ∀ i : Index Z, Shrink (Q i).coordinates.domain (Q i).x,
      ∀ S : (smaller Q s).Pairs, Nonempty (LocalMap (realDiagram S) (realDiagram R)) := by
  obtain ⟨s,⟨F⟩⟩ := project hr (stableSystem hr) Q P hY
  exact ⟨s,fun S => ⟨F.realMap R S⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
