import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafSimpleLoop
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant
import Papers.WP.Proof.Local.CoreSL.AxisToPSL

/-! Straighten the simple original clipped loop to its primitive
hyperbolic geodesic on the literal finite quotient. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign liftForward_projection)
open WP.V5.Stage1.CoherentLift WP.V5.Local.CoreSL
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel FreeLoops PrimitiveAxisBridge Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

set_option maxHeartbeats 600000 in
-- Comparing the four-cusp marking and the precise child generators uses dependent chart aliases.
set_option backward.isDefEq.respectTransparency false in
/-- The two original child folds determine a simple primitive original
closed geodesic, with period equal to the physical Poincaré length. -/
theorem exists_actual_bc_two_leaf_simple_geodesic (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t := actualBCTwoLeafTree p
    let D := R.geometry.atlas
    let H := R.geometry.holonomy
    let vL : OpeningFoldIndex t := ⟨addressVertex (.inl t) [false] (by rfl),by rfl⟩
    let vR : OpeningFoldIndex t := ⟨addressVertex (.inl t) [true] (by rfl),by rfl⟩
    let g := actualFiniteLeafDeck D H vL * actualFiniteLeafDeck D H vR
    let Γ := actualGroup D H
    ∃ a : PSLAxis Γ, InjOn (projection Γ ∘ a.axis) (Ico 0 a.period) ∧
      a.deck = g ∧ a.period = physicalLength (g : PSL2) := by
  intro t D H vL vR g Γ
  let v := addressVertex (.inl t) [] (by rfl)
  let x := vertexLambdas (.inl t) v 1
  let y := vertexLambdas (.inl t) v 2
  let l := R.cusps.lift
  let _ : DiscreteTopology l.group := R.cusps.discrete
  let _ : IsCancelSMul l.group ℍ := R.cusps.free
  let e := liftHomeomorph Γ l
  obtain ⟨f,hSimple,Z,hZ,hEnd⟩ := exists_actual_bc_two_leaf_simple_loop p hp R
  let f' : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface l.group) :=
    ⟨⟨fun s => e.symm (f.map s),e.symm.continuous.comp f.map.continuous⟩,congrArg e.symm f.closed⟩
  have hSimple' : f'.Simple := by
    intro s hs u hu he
    exact hSimple hs hu (e.symm.injective he)
  have hZ' (s : unitInterval) :
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (Z s) = f'.map s := by
    apply e.injective
    change e (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (Z s)) =
      e (e.symm (f.map s))
    rw [e.apply_symm_apply]
    exact (liftForward_projection Γ l (Z s)).trans (hZ s)
  let d := l.equivalence.symm g
  have hd : l.equivalence d = g := l.equivalence.apply_symm_apply g
  have hEnd' : Z 1 = (d : SL(2, ℝ)) • Z 0 := by
    rw [←lift_action Γ l d,hd]
    exact hEnd
  obtain ⟨M,hM,hTr⟩ := actual_bc_two_leaf_child_pair_trace p hp D
  change q M = (D.chart v)⁻¹ * (g : PSL2) * D.chart v at hM
  change Matrix.trace M.val = 2 - (x+y+1)^2/(x*y) at hTr
  obtain ⟨_,h₀,h₁⟩ := actual_bc_two_leaf_root_lambda p
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [h₀]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hS
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hS
  have h4 : 4 < (x+y+1)^2/(x*y) := by
    apply (lt_div_iff₀ (mul_pos hx hy)).mpr
    nlinarith only [sq_nonneg (x-y),hx,hy]
  have hAbs : 2 < |Matrix.trace M.val| := by
    rw [hTr,abs_of_neg (by linarith)]
    linarith
  obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective (D.chart v)
  change q P = D.chart v at hP
  have hPM : q (P*M*P⁻¹) = (g : PSL2) := by
    rw [map_mul,map_mul,map_inv,hP,hM]
    group
  have hQ : (QuotientGroup.mk d.val : PSL2) = QuotientGroup.mk (P*M*P⁻¹) := by
    rw [l.projects,hd]
    exact hPM.symm
  have hHyp : 2 < |Matrix.trace d.val.val| := by
    rcases sl_mk_eq_sign _ _ hQ with h | h
    · rwa [h,trace_conjugate]
    · rw [h]
      change 2 < |Matrix.trace (-(P*M*P⁻¹).val)|
      rwa [Matrix.trace_neg,abs_neg,trace_conjugate]
  let hPrim := primitive_of_simple_hyperbolic_lift l.group f' hSimple' Z hZ' d hEnd' hHyp
  let b := primitiveAxis l.group d hHyp hPrim
  let a := axisToPSL Γ l b
  have hSimpleB : InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ b.axis)
      (Ico 0 b.period) :=
    FreeLoops.injOn_Ico_of_period_congruence _ b.period b.period_pos
      (projected_hyperbolicAxis_congruence l.group f' hSimple' Z hZ' d hEnd' hHyp hPrim)
  have hSimpleA : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period) := by
    intro s hs u hu he
    exact hSimpleB hs hu (e.injective he)
  have hAD : a.deck = g := by
    change l.equivalence ((deckEquiv l.group).symm (deckEquiv l.group d)) = _
    rw [MulEquiv.symm_apply_apply,hd]
  have hPhys : translationLength d.val = physicalLength (g : PSL2) := by
    change physicalLength (QuotientGroup.mk d.val : PSL2) = _
    rw [l.projects,hd]
  exact ⟨a,hSimpleA,hAD,hPhys⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
