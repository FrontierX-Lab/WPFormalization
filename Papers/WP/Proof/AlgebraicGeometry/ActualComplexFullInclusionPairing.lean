import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusionMass

/-! Full inclusion preserves the fundamental pairing on top degree. -/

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


open MeasureTheory
include h in
theorem pairing (U : FiniteCover P N) {M : ℕ} (V : FiniteCover Q M)
    (b : (realDiagram S).evenClass d) :
    U.pair R (F.pullbackQuotient (2 * d) b) = V.pair S b := by
  rw [(h.push U).pair_eq S V]
  obtain ⟨β,rfl⟩ := ((realDiagram S).exactForms (2*d)).mkQ_surjective b
  rw [F.pullbackQuotient_mk,U.pair_mk,(h.push U).pair_mk]
  apply Finset.sum_congr rfl
  intro a _
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  let i := (U.piece a).target
  let x := complexify d z
  let m := Pi.basisFun ℝ (Fin (2 * d))
  change (U.normalized R a).weight x * (F.pullbackForm β.val).val i z m =
    ((h.push U).normalized S a).weight x * β.val.val (F.onIndex i) z m
  rw [← h.normalized_eq U a x]
  by_cases hz : (U.normalized R a).weight x = 0
  · rw [hz,zero_mul,zero_mul]
  have hx : z ∈ (realDiagram R).chart i :=
    (U.normalized R a).inside ((U.normalized R a).supported x hz)
  rw [F.pullbackForm_apply β.val i hx, h.identity, fderiv_id]
  rfl

end FullInclusion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
