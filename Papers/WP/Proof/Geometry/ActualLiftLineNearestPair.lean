import Papers.WP.Proof.Geometry.ActualFiniteGeodesicCutLifts
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Segments
import Mathlib.Topology.Order.Compact

/-! The locally finite distinct lifts of actual geodesic boundary curves
have a closest distinct pair, after reducing the first endpoint to one
original compact period segment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] [DiscreteTopology Δ]

omit [IsCancelSMul Δ ℍ] [DiscreteTopology Δ] in
private theorem translate_axisLift (c : Classes.Primitive Δ) (g h : Δ) :
    (fun z : ℍ => g • z) '' axisLift Δ c h = axisLift Δ c (g * h) := by
  unfold axisLift
  rw [image_image]
  simp only [mul_smul]

omit [DiscreteTopology Δ] in
private theorem normalize_lift_pair
    (F : Finset (Classes.Primitive Δ)) {L M : Set ℍ}
    (hL : L ∈ liftLines Δ F) (hM : M ∈ liftLines Δ F) (hLM : L ≠ M)
    {x y : ℍ} (hx : x ∈ L) (hy : y ∈ M) :
    ∃ c ∈ F, ∃ N ∈ liftLines Δ F, axisLift Δ c 1 ≠ N ∧
      ∃ a ∈ fundamentalSegment Δ c, ∃ b ∈ N, dist a b = dist x y := by
  obtain ⟨c,hc,g,rfl⟩ := hL
  obtain ⟨d,hd,h,rfl⟩ := hM
  obtain ⟨η,t,ht,he,hx'⟩ := lift_point_period_reduction Δ c g x hx
  let N := axisLift Δ d (η⁻¹ * h)
  let a := (Classes.representative Δ c).axis t
  have ha : η⁻¹ • x = a := by rw [← hx', inv_smul_smul]
  have hNot : axisLift Δ c 1 ≠ N := by
    intro hEq
    have he' := congrArg (fun S : Set ℍ => (fun z : ℍ => η • z) '' S) hEq
    change (fun z : ℍ => η • z) '' axisLift Δ c 1 =
      (fun z : ℍ => η • z) '' axisLift Δ d (η⁻¹ * h) at he'
    rw [translate_axisLift, translate_axisLift, mul_one, mul_inv_cancel_left] at he'
    exact hLM (he.symm.trans he')
  refine ⟨c,hc,N,⟨d,hd,η⁻¹ * h,rfl⟩,hNot,a,⟨t,⟨ht.1,ht.2.le⟩,rfl⟩,η⁻¹ • y,?_,?_⟩
  · change η⁻¹ • y ∈ axisLift Δ d (η⁻¹ * h)
    rw [← translate_axisLift]
    exact mem_image_of_mem _ hy
  · rw [← ha]
    exact (isometry_smul ℍ (↑η⁻¹ : SL(2, ℝ))).dist_eq x y

/-- The shortest distance between distinct lifts of original mutually
disjoint geodesics is positive and attained by an original finite-cut pair. -/
theorem exists_actual_closest_distinct_lift_pair
    (F : Finset (Classes.Primitive Δ))
    (hDisjoint : ∀ L ∈ liftLines Δ F, ∀ M ∈ liftLines Δ F, L ≠ M → Disjoint L M)
    (hPair : ∃ L ∈ liftLines Δ F, ∃ M ∈ liftLines Δ F, L ≠ M) :
    ∃ c ∈ F, ∃ N ∈ liftLines Δ F, axisLift Δ c 1 ≠ N ∧
      ∃ a ∈ fundamentalSegment Δ c, ∃ b ∈ N, 0 < dist a b ∧
        ∀ L ∈ liftLines Δ F, ∀ M ∈ liftLines Δ F, L ≠ M →
          ∀ x ∈ L, ∀ y ∈ M, dist a b ≤ dist x y := by
  classical
  obtain ⟨L,hL,M,hM,hLM⟩ := hPair
  obtain ⟨c,hc,g,hg⟩ := hL
  obtain ⟨d,hd,h,hh⟩ := hM
  have hx : g • (Classes.representative Δ c).axis 0 ∈ L :=
    hg ▸ (mem_axisLift Δ c g _).mpr ⟨0,rfl⟩
  have hy : h • (Classes.representative Δ d).axis 0 ∈ M :=
    hh ▸ (mem_axisLift Δ d h _).mpr ⟨0,rfl⟩
  obtain ⟨e,he,E,hE,hENe,a,ha,b,hb,_⟩ :=
    normalize_lift_pair Δ F ⟨c,hc,g,hg⟩ ⟨d,hd,h,hh⟩ hLM hx hy
  let K : Set ℍ := ⋃ c : (↑F : Set (Classes.Primitive Δ)), fundamentalSegment Δ c.val
  have hK : IsCompact K := isCompact_iUnion (fun c => fundamentalSegment_compact Δ c.val)
  obtain ⟨C,_,hC⟩ := hK.isBounded.subset_closedBall_lt 0 UpperHalfPlane.I
  let R := dist a b
  let B := closedBall UpperHalfPlane.I (C + R)
  let T := {N : Set ℍ | N ∈ liftLines Δ F ∧ (N ∩ B).Nonempty}
  let : Finite T := (finite_lifts_meeting_compact Δ F B (isCompact_closedBall _ _)).to_subtype
  let J := {j : (↑F : Set (Classes.Primitive Δ)) × T // axisLift Δ j.1.val 1 ≠ j.2.val}
  let W : Set (ℍ × ℍ) := ⋃ j : J, fundamentalSegment Δ j.val.1.val ×ˢ (j.val.2.val ∩ B)
  have hCompact : IsCompact W := isCompact_iUnion fun (j : J) => by
    have hJ : j.val.2.val ∈ liftLines Δ F := j.val.2.property.1
    obtain ⟨d,_,h,hd⟩ := hJ
    exact (fundamentalSegment_compact Δ j.val.1.val).prod
      ((isCompact_closedBall _ _).inter_left (hd.symm ▸ axisLift_closed Δ d h))
  have hMem {c : Classes.Primitive Δ} (hc : c ∈ F) {N : Set ℍ}
      (hN : N ∈ liftLines Δ F) (hNe : axisLift Δ c 1 ≠ N)
      {x y : ℍ} (hx : x ∈ fundamentalSegment Δ c) (hy : y ∈ N) (hR : dist x y ≤ R) :
      (x,y) ∈ W := by
    have hxK : x ∈ K := mem_iUnion.mpr ⟨⟨c,hc⟩,hx⟩
    have hxC := mem_closedBall.mp (hC hxK)
    have hyB : y ∈ B := mem_closedBall.mpr (by
      have hDist := dist_triangle y x UpperHalfPlane.I
      rw [dist_comm y x] at hDist
      linarith only [hDist,hxC,hR])
    exact mem_iUnion.mpr ⟨⟨⟨⟨c,hc⟩,⟨N,hN,y,hy,hyB⟩⟩,hNe⟩,hx,hy,hyB⟩
  have hAb : (a,b) ∈ W := hMem he hE hENe ha hb le_rfl
  obtain ⟨p,hp,hmin⟩ := hCompact.exists_isMinOn ⟨(a,b),hAb⟩
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp
  have hx : p.1 ∈ axisLift Δ j.val.1.val 1 := by
    obtain ⟨t,_,ht⟩ := hj.1
    exact (mem_axisLift Δ _ _ _).mpr ⟨t,by simpa using ht⟩
  have hDisj := hDisjoint (axisLift Δ j.val.1.val 1) ⟨_,j.val.1.property,1,rfl⟩
    j.val.2.val j.val.2.property.1 j.property
  have hPos : 0 < dist p.1 p.2 := dist_pos.mpr
    (fun heq => disjoint_left.mp hDisj hx (heq.symm ▸ hj.2.1))
  refine ⟨j.val.1.val,j.val.1.property,j.val.2.val,j.val.2.property.1,
    j.property,p.1,hj.1,p.2,hj.2.1,hPos,?_⟩
  intro L hL M hM hNe x hx y hy
  by_cases hbnd : dist x y ≤ R
  · obtain ⟨c,hc,N,hN,hNe,a,ha,b,hb,hd⟩ := normalize_lift_pair Δ F hL hM hNe hx hy
    have h := hmin (hMem hc hN hNe ha hb (hd.trans_le hbnd))
    exact h.trans_eq hd
  · exact (hmin hAb).trans (le_of_not_ge hbnd)


/-- The actual open tubes of distinct original lifts stay disjoint up to
their first common radius. Two of their distance boundaries touch there. -/
theorem exists_actual_first_lift_contact
    (F : Finset (Classes.Primitive Δ))
    (hDisjoint : ∀ L ∈ liftLines Δ F, ∀ M ∈ liftLines Δ F, L ≠ M → Disjoint L M)
    (hPair : ∃ L ∈ liftLines Δ F, ∃ M ∈ liftLines Δ F, L ≠ M) :
    ∃ r > 0,
      (∀ L ∈ liftLines Δ F, ∀ M ∈ liftLines Δ F, L ≠ M →
        Disjoint {z : ℍ | infDist z L < r} {z : ℍ | infDist z M < r}) ∧
      ∃ L ∈ liftLines Δ F, ∃ M ∈ liftLines Δ F, L ≠ M ∧
        ∃ z : ℍ, infDist z L = r ∧ infDist z M = r := by
  obtain ⟨c,hc,N,hN,hNe,a,ha,b,hb,hPos,hMin⟩ :=
    exists_actual_closest_distinct_lift_pair Δ F hDisjoint hPair
  let L := axisLift Δ c 1
  have hL : L ∈ liftLines Δ F := ⟨c,hc,1,rfl⟩
  have haL : a ∈ L := by
    obtain ⟨t,_,ht⟩ := ha
    exact (mem_axisLift Δ _ _ _).mpr ⟨t,by simpa using ht⟩
  let r := dist a b / 2
  have hr : 0 < r := div_pos hPos (by norm_num)
  refine ⟨r,hr,?_,L,hL,N,hN,hNe,?_⟩
  · intro U hU V hV hUV
    have hNon (S : Set ℍ) (hS : S ∈ liftLines Δ F) : S.Nonempty := by
      obtain ⟨d,_,g,rfl⟩ := hS
      exact ⟨_,(mem_axisLift Δ d g _).mpr ⟨0,rfl⟩⟩
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,hxz⟩ := (Metric.infDist_lt_iff (hNon U hU)).mp hz
    obtain ⟨y,hy,hyz⟩ := (Metric.infDist_lt_iff (hNon V hV)).mp hz'
    have hNear := dist_triangle x z y
    rw [dist_comm x z] at hNear
    have hLower := hMin U hU V hV hUV x hx y hy
    dsimp [r] at hxz hyz
    linarith only [hNear,hLower,hxz,hyz]
  · obtain ⟨f,hf,h₀,h₁⟩ := WP.V5.Stage1.FirstExteriorArc.exists_oriented_isometric_line a b
      (dist_pos.mp hPos)
    let z := f r
    have hza : dist z a = r := by
      change dist (f r) a = r
      rw [←h₀,hf.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hr]
    have hzb : dist z b = r := by
      change dist (f r) b = r
      rw [←h₁,hf.dist_eq,Real.dist_eq,
        abs_of_neg (by dsimp [r]; linarith only [hPos])]
      dsimp [r]
      ring
    refine ⟨z,le_antisymm ((infDist_le_dist_of_mem haL).trans_eq hza) ?_,
      le_antisymm ((infDist_le_dist_of_mem hb).trans_eq hzb) ?_⟩
    · apply (Metric.le_infDist ⟨a,haL⟩).mpr
      intro x hx
      have h := hMin L hL N hN hNe x hx b hb
      have hTriangle := dist_triangle x z b
      rw [dist_comm x z,hzb] at hTriangle
      dsimp [r] at hTriangle ⊢
      linarith only [h,hTriangle]
    · apply (Metric.le_infDist ⟨b,hb⟩).mpr
      intro y hy
      have h := hMin L hL N hN hNe a haL y hy
      have hTriangle := dist_triangle a z y
      rw [dist_comm a z,hza] at hTriangle
      dsimp [r] at hTriangle ⊢
      linarith only [h,hTriangle]

end WP.Geometry.HyperbolicModel.FiniteCut
