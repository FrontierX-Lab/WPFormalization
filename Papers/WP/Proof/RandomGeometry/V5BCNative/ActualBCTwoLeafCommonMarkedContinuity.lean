import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafCommonMarkedFamily

/-! The original two-leaf geometry varies continuously in one fixed
marked space. Each original based fold has a literal continuous matrix. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead SideDevelopment WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.CoreMarking

local notation "proj" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

private theorem bc_child_fold_continuous (j : Fin 3) :
    Continuous (fun c : ℝ => proj (bcChildFoldSL j c)) := by
  let f (c : ℝ) := (sideFrameSL 0 * reversalSL c * (sideFrameSL j)⁻¹)⁻¹
  have hf : Continuous f := ((continuous_const.mul continuous_reversalSL).mul continuous_const).inv
  have h : Continuous (fun c : ℝ => f c * leafTranslationSL * (f c)⁻¹) :=
    (hf.mul continuous_const).mul hf.inv
  exact QuotientGroup.continuous_mk.comp h

private def bcTwoLeafFoldReadout (p : ℝ × ℝ) (j : Fin 3) : PSL2 :=
  let u := bcAngleLogLambdaRatios p
  let A := developingStep 0 0 (u.1-u.2)
  ![leafTranslation,A * proj (bcChildFoldSL 1 u.2) * A⁻¹,
    A * proj (bcChildFoldSL 2 (-u.1)) * A⁻¹] j

set_option maxHeartbeats 730000 in
-- The root frame is read at the actual cubic vertex of the same dependent atlas.
private theorem bc_two_leaf_fold_readout_actual (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) (j : Fin 3) :
    (bcTwoLeafBasedFold p R j : PSL2) = bcTwoLeafFoldReadout p j := by
  let t := actualBCTwoLeafTree p
  let D := R.geometry.atlas
  let r := rootVertex (.inl t)
  let v := addressVertex (.inl t) [] (by rfl)
  let x := vertexLambdas (.inl t) v 1
  let y := vertexLambdas (.inl t) v 2
  let u := bcAngleLogLambdaRatios p
  let A := developingStep 0 0 (u.1-u.2)
  obtain ⟨h₀,hx₀,hy₀⟩ := actual_bc_two_leaf_root_lambda p
  have hRoot : vertexLambdas (.inl t) v 0 = 1 := h₀
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [hx₀]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hS
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [hy₀]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hS
  have hU := actual_bc_two_leaf_cubic_log_ratios p hp
  change u = (Real.log x - Real.log (vertexLambdas (.inl t) v 0),
    Real.log y - Real.log (vertexLambdas (.inl t) v 0)) at hU
  have hU' : u = (Real.log x,Real.log y) := by simpa only [hRoot,Real.log_one,sub_zero] using hU
  have hxU : u.1 = Real.log x := congrArg Prod.fst hU'
  have hyU : u.2 = Real.log y := congrArg Prod.snd hU'
  have hCenter : vertexCentre (.inl t) v 0 = u.1-u.2 := by
    change sideCentre (vertexLambdas (.inl t) v) 0 = _
    rw [hxU,hyU]
    have hR : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    simp only [sideCentre,ite_true,horocycleData,hRoot,one_mul]
    change (Real.log (Real.sqrt 2 * x / y) - Real.log (Real.sqrt 2 * y / x)) / 2 = _
    rw [Real.log_div (mul_ne_zero hR.ne' hx.ne') hy.ne',
      Real.log_div (mul_ne_zero hR.ne' hy.ne') hx.ne',
      Real.log_mul hR.ne' hx.ne',Real.log_mul hR.ne' hy.ne']
    ring
  have hAdj : AdjacentSides (.inl t) r 0 v 0 :=
    ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have hChart : D.chart v = A := by
    have h := chart_step D r v 0 0 hAdj
    have hZero : vertexCentre (.inl t) r 0 = 0 := rfl
    rw [D.root_chart,hZero,hCenter,one_mul,zero_add] at h
    exact h
  obtain ⟨_,hL,hR⟩ := actual_bc_two_leaf_fold_matrices p hp D
  fin_cases j
  · change D.chart r * leafTranslation * (D.chart r)⁻¹ = leafTranslation
    rw [D.root_chart]
    simp
  · change foldGenerator D (addressVertex (.inl t) [false] (by rfl)) =
      A * proj (bcChildFoldSL 1 u.2) * A⁻¹
    rw [hyU,hL,hChart]
    group
    rfl
  · change foldGenerator D (addressVertex (.inl t) [true] (by rfl)) =
      A * proj (bcChildFoldSL 2 (-u.1)) * A⁻¹
    rw [hxU,hR,hChart]
    group
    rfl

private theorem bc_two_leaf_fold_readout_continuous (j : Fin 3) :
    Continuous (fun p : actualBCTwoLeafOpenCell => bcTwoLeafFoldReadout p.1 j) := by
  let u (p : actualBCTwoLeafOpenCell) := bcAngleLogLambdaRatios p.1
  have hu₀ : ContinuousOn bcAngleLogLambdaRatios actualBCTwoLeafOpenCell := by
    intro p hp
    have h := hasFDerivAt_bc_angle_log_lambda_ratios p.1 p.2 hp.1 hp.2.1 hp.2.2
    exact h.continuousAt.continuousWithinAt
  have hu : Continuous u := hu₀.domRestrict
  let A (p : actualBCTwoLeafOpenCell) := developingStep 0 0 ((u p).1-(u p).2)
  have hA : Continuous A := (continuous_developingStep _ _).comp (hu.fst.sub hu.snd)
  fin_cases j
  · exact continuous_const
  · exact (hA.mul ((bc_child_fold_continuous 1).comp hu.snd)).mul hA.inv
  · exact (hA.mul ((bc_child_fold_continuous 2).comp hu.fst.neg)).mul hA.inv

/-- Realization choices do not affect continuity of the actual
representation, since every based generator is fixed by the angle data. -/
theorem continuous_actual_bc_two_leaf_varying_representation (p : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : ∀ q : actualBCTwoLeafOpenCell, FiniteRealization (actualBCTwoLeafTree q.1)) :
    Continuous (fun q : actualBCTwoLeafOpenCell =>
      bcTwoLeafVaryingRepresentation p q.1 R (S q)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro g
  change Continuous (fun q : actualBCTwoLeafOpenCell =>
    (bcTwoLeafVaryingRepresentation p q.1 R (S q)).hom g)
  obtain ⟨w,rfl⟩ := (bcTwoLeafWordEquiv p R).surjective g
  have h (j : Fin 3) : Continuous (fun q : actualBCTwoLeafOpenCell =>
      (bcTwoLeafVaryingRepresentation p q.1 R (S q)).hom
        (bcTwoLeafWordEquiv p R (FreeGroup.of j))) := by
    convert bc_two_leaf_fold_readout_continuous j using 1
    funext q
    rw [bc_two_leaf_word_equiv_fold]
    change (bcTwoLeafDeckChange p q.1 R (S q) (bcTwoLeafBasedFold p R j) : PSL2) =
      bcTwoLeafFoldReadout q.1 j
    have hMap : bcTwoLeafDeckChange p q.1 R (S q) (bcTwoLeafBasedFold p R j) =
        bcTwoLeafBasedFold q.1 (S q) j := bc_two_leaf_deck_change_fold p q.1 R (S q) j
    rw [hMap]
    exact bc_two_leaf_fold_readout_actual q.1 q.2 (S q) j
  induction w using FreeGroup.induction_on with
  | one => simpa only [map_one] using
      (continuous_const : Continuous (fun _ : actualBCTwoLeafOpenCell => (1 : PSL2)))
  | of j => exact h j
  | inv_of j _ =>
      convert (h j).inv using 1
      funext q
      simp only [map_inv,Pi.inv_apply]
  | mul a b ha hb =>
      convert ha.mul hb using 1
      funext q
      simp only [map_mul,Pi.mul_apply]

/-- The common original marked class is continuous on the whole strict
two-leaf angle cell, for the ordinary finite-ends marking input. -/
theorem continuous_actual_bc_two_leaf_common_marked_class
    (hClassical : ClassicalOrientedFiniteEndsMarking) (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : ∀ q : actualBCTwoLeafOpenCell, FiniteRealization (actualBCTwoLeafTree q.1)) :
    Continuous (fun q : actualBCTwoLeafOpenCell =>
      toMarkedClass (bcTwoLeafVaryingMarked hClassical p q.1 hp q.2 R (S q))) :=
  continuous_quot_mk.comp
    ((continuous_actual_bc_two_leaf_varying_representation p R S).subtype_mk _)

end WP.V5.Brownian.BC.FiniteForestGeometry
