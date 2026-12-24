import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusion

/-! The total mass and normalized cutoffs are unchanged on all charts in a full inclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g n}
  {P : Pieces Y d} {Q : Pieces Z d}


namespace FullInclusion
variable {R : P.Pairs} {S : Q.Pairs} {F : OpenSmoothChartMap (realDiagram R) (realDiagram S)}
    (h : FullInclusion R S F) {N : ℕ}


theorem mass_eq (u : Cutoff P) (i : Index Y) (x : Model d)
    (hx : x ∈ (P i).coordinates.domain) :
    mass R u i x = mass S (h.transport u) (F.onIndex i) x := by
  rw [mass_sheets R u hx,mass_sheets S _ (h.domain i ▸ hx)]
  let e : P.Sheets i u.target x u.support ≃ Q.Sheets (F.onIndex i)
      (F.onIndex u.target) x u.support :=
    Equiv.sigmaCongrRight fun y => (h.hom i u.target x y.val hx (u.inside y.property)).some
  exact finsum_eq_of_bijective e e.bijective fun _ => rfl

theorem total_eq (U : FiniteCover P N) (i : Index Y) (x : Model d)
    (hx : x ∈ (P i).coordinates.domain) :
    U.total R i x = (h.push U).total S (F.onIndex i) x :=
  Finset.sum_congr rfl fun a _ => h.mass_eq (U.piece a) i x hx

theorem normalized_eq (U : FiniteCover P N) (a : Fin N) (x : Model d) :
    (U.normalized R a).weight x = ((h.push U).normalized S a).weight x := by
  let u := U.piece a
  change u.weight x / U.total R u.target x =
    u.weight x / (h.push U).total S (F.onIndex u.target) x
  by_cases hx : u.weight x = 0
  · rw [hx,zero_div,zero_div]
  rw [h.total_eq U u.target x (u.inside (u.supported x hx))]

end FullInclusion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
