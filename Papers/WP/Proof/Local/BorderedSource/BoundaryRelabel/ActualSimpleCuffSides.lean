import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffSides
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates

/-! Any actual simple primitive replacement axis carries the original
physical CutSides data at its selected lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness (axis_eq_shift mem_range_axis_iff)
open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)
open WP.Geometry.HyperbolicCusps (horizontalCoordinates)

private theorem actual_psl_axis_normalization {R : SurfaceGroup} (a : PSLAxis R) :
    ∃ P : SL(2,ℝ), ∀ t, a.axis t = P • WP.Geometry.HyperbolicModel.Axial.axis t := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a.deck : PSL2)
  have hAx : IsAxial (QuotientGroup.mk A : PSL2) := hA.symm ▸
    ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hHyper := (isAxial_mk_iff A).mp hAx
  have hMove (t : ℝ) : A • a.axis t = a.axis (t+a.period) := by
    change (QuotientGroup.mk A : PSL2) • a.axis t = _
    rw [hA,a.translates]
  obtain ⟨s,hs⟩ := axis_eq_shift A hHyper a.axis a.isometry a.period a.period_pos hMove
  let P := conjugator A hHyper * WP.Geometry.HyperbolicModel.Axial.diagonal s
  refine ⟨P,fun t => ?_⟩
  rw [hs]
  change conjugator A hHyper • WP.Geometry.HyperbolicModel.Axial.axis (t+s) =
    (conjugator A hHyper * WP.Geometry.HyperbolicModel.Axial.diagonal s) •
      WP.Geometry.HyperbolicModel.Axial.axis t
  rw [mul_smul,WP.Geometry.HyperbolicModel.Axial.diagonal_axis]

/-- The physical normalization, both strict adjacent regions, and the
literal cyclic wall group exist at every selected simple primitive axis. -/
theorem actual_simple_psl_cuff_sides (R : SurfaceGroup) (a : PSLAxis R)
    (ha : InjOn (projection R ∘ a.axis) (Ico 0 a.period)) :
    Nonempty (CutSides a) := by
  obtain ⟨P,hNorm⟩ := actual_psl_axis_normalization a
  let cut : Fin 1 → PSLAxis R := fun _ => a
  have hCut : CutTree.IsSimpleCut R cut :=
    ⟨fun _ => ha,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  let W : CutTree.LiftedWall R cut := CutTree.originalLiftedWall R cut 0 1
  have hW : W.val = range a.axis := by
    change (fun z : ℍ => ((1 : Deck R) : PSL2) • z) '' range a.axis = range a.axis
    simp only [Subgroup.coe_one,one_smul,image_id']
  let J : CutPoint a ≃ₜ CutTree.CutPoint R cut := Homeomorph.setCongr (singleton_physical_cutOpen R a).symm
  let j := J.continuous.connectedComponentsMap
  have hj : Bijective j := by
    constructor
    · intro c d h
      obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨q,rfl⟩ := ConnectedComponents.surjective_coe d
      exact congrArg J.symm.continuous.connectedComponentsMap h
    · intro c
      obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
      exact ⟨ConnectedComponents.mk (J.symm p),congrArg ConnectedComponents.mk (J.apply_symm_apply p)⟩
  let H := Equiv.ofBijective j hj
  have hRegion (c : CutComponent a) : CutTree.componentRegion R cut (H c) = componentRegion a c := by
    ext x
    constructor
    · rintro ⟨hp,hX⟩
      refine ⟨J.symm ⟨x,hp⟩,?_,rfl⟩
      apply hj.injective
      exact (congrArg ConnectedComponents.mk (J.apply_symm_apply ⟨x,hp⟩)).trans hX
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(J p).property,congrArg j hp⟩
  let χ (z : ℍ) : ℝ := (P⁻¹ • z).re
  have hχ : Continuous χ := UpperHalfPlane.continuous_re.comp (isometry_smul ℍ P⁻¹).continuous
  have hLine (z : ℍ) : χ z = 0 ↔ z ∈ W.val := by
    rw [hW,← mem_range_axis_iff]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,(hNorm t).trans
        (by rw [ht,smul_inv_smul])⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t,by rw [hNorm,inv_smul_smul]⟩
  obtain ⟨c,d,hcd,_,_,hc,hd,hGerm⟩ := CutTree.wall_two_chambers R cut hCut W
  have hConst (v : CutTree.Vertex R cut) (z w : ℍ)
      (hz : z ∈ CutTree.componentRegion R cut v) (hw : w ∈ CutTree.componentRegion R cut v) :
      (0 < χ z ↔ 0 < χ w) ∧ (χ z < 0 ↔ χ w < 0) := by
    obtain ⟨p,hp⟩ := ConnectedComponents.surjective_coe v
    have hConn : IsPreconnected (CutTree.componentRegion R cut v) := by
      rw [CutTree.componentRegion_eq_componentIn R cut v p hp]
      exact isPreconnected_connectedComponentIn
    have hNonzero (q : ℍ) (hq : q ∈ CutTree.componentRegion R cut v) : χ q ≠ 0 := by
      intro he
      have hValue := (CutTree.wallValue_eq_zero_iff R cut W q).mpr ((hLine q).mp he)
      exact (CutTree.mem_cutOpen_iff_wallValue R cut q).mp hq.1 W hValue
    rcases same_strict_sign hConn χ hχ.continuousOn hNonzero z w hz hw with hp | hn
    · exact ⟨iff_of_true hp.1 hp.2,iff_of_false hp.1.not_gt hp.2.not_gt⟩
    · exact ⟨iff_of_false hn.1.not_gt hn.2.not_gt,iff_of_true hn.1 hn.2⟩
  let line (t : ℝ) : ℍ := P • horizontalCoordinates.symm (t,0)
  have hLineCont : Continuous line := (isometry_smul ℍ P).continuous.comp
    (horizontalCoordinates.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hRead (t : ℝ) : χ (line t) = t := by
    change (P⁻¹ • (P • horizontalCoordinates.symm (t,0))).re = _
    rw [inv_smul_smul]
    rfl
  obtain ⟨U,hU,h0,hCover⟩ := hGerm (line 0) ((hLine _).mp (hRead 0))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage hLineCont).mem_nhds (show (0:ℝ) ∈ line ⁻¹' U from h0))
  let p := line (ε/2)
  let q := line (-(ε/2))
  have hp : 0 < χ p := (hRead _).symm ▸ half_pos hε
  have hq : χ q < 0 := (hRead _).symm ▸ neg_lt_zero.mpr (half_pos hε)
  have hUP : p ∈ U := hBall (by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (half_pos hε).le]
    linarith only [hε])
  have hUQ : q ∈ U := hBall (by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_neg,abs_of_nonneg (half_pos hε).le]
    linarith only [hε])
  have hP : p ∈ CutTree.componentRegion R cut c ∨ p ∈ CutTree.componentRegion R cut d := by
    rcases hCover hUP with (h | h) | h
    · exact (hp.ne' ((hLine p).mpr h)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hQ : q ∈ CutTree.componentRegion R cut c ∨ q ∈ CutTree.componentRegion R cut d := by
    rcases hCover hUQ with (h | h) | h
    · exact (hq.ne ((hLine q).mpr h)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hOrdered :
      ∃ l r : CutTree.Vertex R cut,
      W.val ⊆ frontier (CutTree.componentRegion R cut l) ∧
      W.val ⊆ frontier (CutTree.componentRegion R cut r) ∧
      (∀ z ∈ CutTree.componentRegion R cut l, χ z < 0) ∧
      ∀ z ∈ CutTree.componentRegion R cut r, 0 < χ z := by
    rcases hP with hP | hP <;> rcases hQ with hQ | hQ
    · exact (hq.not_gt ((hConst c p q hP hQ).1.mp hp)).elim
    · exact ⟨d,c,hd,hc,fun z hz => (hConst d q z hQ hz).2.mp hq,
        fun z hz => (hConst c p z hP hz).1.mp hp⟩
    · exact ⟨c,d,hc,hd,fun z hz => (hConst c q z hQ hz).2.mp hq,
        fun z hz => (hConst d p z hP hz).1.mp hp⟩
    · exact (hq.not_gt ((hConst d p q hP hQ).1.mp hp)).elim
  obtain ⟨v,w,hvF,hwF,hv,hw⟩ := hOrdered
  let L := H.symm v
  let U' := H.symm w
  have hL : CutTree.componentRegion R cut v = componentRegion a L :=
    (congrArg (CutTree.componentRegion R cut) (H.apply_symm_apply _)).symm.trans (hRegion _)
  have hR : CutTree.componentRegion R cut w = componentRegion a U' :=
    (congrArg (CutTree.componentRegion R cut) (H.apply_symm_apply _)).symm.trans (hRegion _)
  have hStab : CutTree.wallStabilizer R cut W = wallStabilizer a := by
    ext g
    rw [CutTree.mem_wallStabilizer_iff_move]
    change CutTree.moveWall R cut g W = W ↔
      (fun z : ℍ => (g : PSL2) • z) '' range a.axis = range a.axis
    rw [Subtype.ext_iff]
    change (fun z : ℍ => (g : PSL2) • z) '' W.val = W.val ↔ _
    rw [hW]
  have hEdge (z : CutTree.Vertex R cut) (hz : W.val ⊆ frontier (CutTree.componentRegion R cut z)) :
      wallStabilizer a ≤ componentStabilizer a (H.symm z) := by
    intro g hg
    have h := CutTree.wallStabilizer_fixes_chamber R cut hCut W g (hStab.symm ▸ hg) z hz
    have h' := (CutTree.mem_componentStabilizer_iff_region R cut z g).mp
      ((CutTree.mem_componentStabilizer_iff R cut z g).mpr h)
    have hZ : CutTree.componentRegion R cut z = componentRegion a (H.symm z) :=
      (congrArg (CutTree.componentRegion R cut) (H.apply_symm_apply z)).symm.trans (hRegion _)
    rw [hZ] at h'
    exact h'
  refine ⟨{
    normalization := P
    normalizedAxis := hNorm
    simpleLifts := ?_
    left := L
    right := U'
    leftFrontier := by
      change range a.axis ⊆ frontier (componentRegion a L)
      rw [←hL,←hW]
      exact hvF
    rightFrontier := by
      change range a.axis ⊆ frontier (componentRegion a U')
      rw [←hR,←hW]
      exact hwF
    leftSide := ?_
    rightSide := ?_
    edgeCyclic := ?_
    edgeLeft := hEdge v hvF
    edgeRight := hEdge w hwF }⟩
  · intro g
    by_cases h : W = CutTree.moveWall R cut g W
    · exact Or.inr (by
        have he := congrArg Subtype.val h.symm
        change (fun z : ℍ => (g : PSL2) • z) '' W.val = W.val at he
        rwa [hW] at he)
    · have he := CutTree.native_lifted_walls_disjoint R cut hCut h
      change Disjoint W.val ((fun z : ℍ => (g : PSL2) • z) '' W.val) at he
      rw [hW] at he
      exact Or.inl he
  · intro z hz
    exact ⟨P⁻¹ • z, hv z (hL.symm ▸ hz), smul_inv_smul P z⟩
  · intro z hz
    exact ⟨P⁻¹ • z, hw z (hR.symm ▸ hz), smul_inv_smul P z⟩
  · have h := CutTree.wallStabilizer_eq_primitive_zpowers R cut W 0 1 (by
      rw [hW]
      change range a.axis = (fun z : ℍ => ((1 : Deck R) : PSL2) • z) '' range a.axis
      simp only [Subgroup.coe_one,one_smul,image_id'])
    rw [hStab] at h
    simpa only [cut,inv_one,one_mul,mul_one] using h

#print axioms actual_simple_psl_cuff_sides

end WP.V5.Local.BorderedSource
