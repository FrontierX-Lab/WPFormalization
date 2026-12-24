import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCStitchedChamberLoop

/-! The clipped arcs of the original BC chamber give a simple loop on
the literal finite quotient, with child-product monodromy. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.External.ShortLoopStraighteningGeometry

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

private theorem bc_leaf_deck_chart_action {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (H : HolonomyRegularity D) (v : Vertex (.inl t)) (w : OpeningFoldIndex t) (M : SL(2, ℝ))
    (hM : q M = (D.chart v)⁻¹ * foldGenerator D w.val * D.chart v) (z : ℍ) :
    (actualFiniteLeafDeck D H w : PSL2) • (D.chart v • z) = D.chart v • (M • z) := by
  change foldGenerator D w.val • (D.chart v • z) =
    D.chart v • ((QuotientGroup.mk M : PSL2) • z)
  rw [show (QuotientGroup.mk M : PSL2) = _ from hM,←mul_smul,←mul_smul]
  congr 1
  group

private theorem bc_leaf_deck_chart_action_inv {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (H : HolonomyRegularity D) (v : Vertex (.inl t)) (w : OpeningFoldIndex t) (M : SL(2, ℝ))
    (hM : q M = (D.chart v)⁻¹ * foldGenerator D w.val * D.chart v) (z : ℍ) :
    ((actualFiniteLeafDeck D H w)⁻¹ : PSL2) • (D.chart v • z) = D.chart v • (M⁻¹ • z) := by
  have h := bc_leaf_deck_chart_action D H v w M hM (M⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [←h,inv_smul_smul]

set_option maxHeartbeats 600000 in
-- All four original chamber contacts are identified in the same dependent atlas.
set_option backward.isDefEq.respectTransparency false in
/-- The literal child-product class has a simple representative on the
original two-leaf quotient, with the stated lift and monodromy. -/
theorem exists_actual_bc_two_leaf_simple_loop (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t : StrictFiniteTree 0 := ⟨actualBCTwoLeafTree p,(actual_bc_two_leaf_strict_iff p).mpr hp⟩
    let D := R.geometry.atlas
    let H := R.geometry.holonomy
    let vL : OpeningFoldIndex t.val :=
      ⟨addressVertex (.inl t.val) [false] (by rfl),by rfl⟩
    let vR : OpeningFoldIndex t.val :=
      ⟨addressVertex (.inl t.val) [true] (by rfl),by rfl⟩
    let g := actualFiniteLeafDeck D H vL * actualFiniteLeafDeck D H vR
    let Γ := actualGroup D H
    ∃ f : ClosedLoop (OrbitSurface Γ), f.Simple ∧
      ∃ Z : ContinuousMap unitInterval ℍ,
        (∀ s, projection Γ (Z s) = f.map s) ∧ Z 1 = (g : PSL2) • Z 0 := by
  intro t D H vL vR g Γ
  let v := addressVertex (.inl t.val) [] (by rfl)
  let x := vertexLambdas (.inl t.val) v 1
  let y := vertexLambdas (.inl t.val) v 2
  let A := bcChildFoldSL 1 (Real.log y)
  let B := bcChildFoldSL 2 (-Real.log x)
  obtain ⟨_,h₀,h₁⟩ := actual_bc_two_leaf_root_lambda p
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t.val) v 1
    rw [h₀]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hS
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t.val) v 2
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hS
  have hTr : Matrix.trace (A * B).val = 2 - (x+y+1)^2/(x*y) :=
    bc_cubic_child_pair_trace x y hx hy
  have hNeg : Matrix.trace (A * B).val < -2 := by
    rw [hTr]
    have hQ : 4 < (x+y+1)^2/(x*y) := by
      apply (lt_div_iff₀ (mul_pos hx hy)).mpr
      nlinarith only [sq_nonneg (x-y),hx,hy]
    linarith
  have hAB : 2 < |Matrix.trace (A*B : SL(2, ℝ)).val| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hBA : 2 < |Matrix.trace (B*A : SL(2, ℝ)).val| := by
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_mul_comm,
      ←Matrix.SpecialLinearGroup.coe_mul]
    exact hAB
  obtain ⟨r,hr,l,hl,r',hr',l',hl',hR,hL,⟨F⟩,⟨G⟩⟩ :=
    actual_bc_two_leaf_clipped_axis_arcs p hp R hAB hBA
  obtain ⟨_,hA,hB⟩ := actual_bc_two_leaf_fold_matrices p hp D
  change q A = (D.chart v)⁻¹ * foldGenerator D vL.val * D.chart v at hA
  change q B = (D.chart v)⁻¹ * foldGenerator D vR.val * D.chart v at hB
  let a := actualFiniteLeafDeck D H vL
  let b := actualFiniteLeafDeck D H vR
  have hABr : (b : PSL2) • (D.chart v • r) = D.chart v • r' := by
    rw [bc_leaf_deck_chart_action D H v vR B hB,←hR]
  have hABl' : (a⁻¹ : PSL2) • (D.chart v • l) = D.chart v • l' := by
    rw [bc_leaf_deck_chart_action_inv D H v vL A hA,←hL]
  have hABr' : (b⁻¹ : PSL2) • (D.chart v • r') = D.chart v • r := by
    rw [←hABr,inv_smul_smul]
  have hABl : (a : PSL2) • (D.chart v • l') = D.chart v • l := by
    rw [←hABl',smul_inv_smul]
  have hD := bc_two_leaf_child_product_axes_disjoint x y hx hy hAB hBA
  obtain ⟨f,hSimple,Z,hZ,hEnd⟩ := actual_bc_stitch_clipped_chamber_arcs t R v F G hD a b hABr hABl
    (actual_bc_chamber_projection_fold_candidates t R v vR false hr.2 hABr')
    (actual_bc_chamber_projection_fold_candidates t R v vL true hl.2 hABl)
    (actual_bc_chamber_projection_fold_candidates t R v vR true hr'.2 hABr)
    (actual_bc_chamber_projection_fold_candidates t R v vL false hl'.2 hABl')
  exact ⟨f,hSimple,Z,hZ,hEnd⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
