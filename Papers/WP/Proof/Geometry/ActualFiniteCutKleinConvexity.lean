import Papers.WP.Proof.Geometry.ActualFiniteCutLocalBoundary
import Papers.WP.Proof.Geometry.KleinConvexHull
import Papers.WP.Proof.Geometry.CompactConvexTrueFaces
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet

open ConvexDomain

lemma cut_affine_combo (P : SL(2, ℝ)) (v w : ℂ) (a b : ℝ) (hab : a + b = 1) :
    boundaryAxisAffine P (a • v + b • w) =
      a * boundaryAxisAffine P v + b * boundaryAxisAffine P w := by
  simp only [boundaryAxisAffine_numerator]
  have h := congrArg Complex.re
    (kleinActionNumer_combo (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) v w a b hab)
  simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using h

/-- A continuous real function avoiding zero has the same strict sign on a connected set. -/
lemma same_strict_sign {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) (f : X → ℝ) (hf : ContinuousOn f S)
    (hzero : ∀ x ∈ S, f x ≠ 0) (p q : X) (hp : p ∈ S) (hq : q ∈ S) :
    (0 < f p ∧ 0 < f q) ∨ (f p < 0 ∧ f q < 0) := by
  rcases lt_or_gt_of_ne (hzero p hp) with hpneg | hppos
  · right
    refine ⟨hpneg, ?_⟩
    by_contra hqn
    have hqpos : 0 < f q := lt_of_le_of_ne (le_of_not_gt hqn) (Ne.symm (hzero q hq))
    obtain ⟨x, hx, he⟩ := hS.intermediate_value hp hq hf ⟨hpneg.le, hqpos.le⟩
    exact hzero x hx he
  · left
    refine ⟨hppos, ?_⟩
    by_contra hqn
    have hqneg : f q < 0 := lt_of_le_of_ne (le_of_not_gt hqn) (hzero q hq)
    obtain ⟨x, hx, he⟩ := hS.intermediate_value hq hp hf ⟨hqneg.le, hppos.le⟩
    exact hzero x hx he

lemma weighted_pos (u v a b : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * u + b * v := by
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by linarith
    simpa only [zero_mul, zero_add, hb', one_mul] using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]

lemma component_lineForm_ne_zero (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (c : Classes.Primitive Δ) (hc : c ∈ F) (γ : Δ) (x : ℍ)
    (hx : x ∈ cutComponent Δ F z) : boundaryAxisAffine (liftFrame Δ c γ) (klein x) ≠ 0 := by
  intro h
  have hline := (axisLift_eq_normalized Δ c γ).symm ▸ (boundaryAxisAffine_zero_iff _ x).mp h
  have hcut : x ∈ upstairsCut Δ F := by
    rw [upstairsCut_eq_union]
    exact mem_iUnion.mpr ⟨axisLift Δ c γ,
      mem_iUnion.mpr ⟨⟨c, hc, γ, rfl⟩, hline⟩⟩
  exact (cutComponent_subset Δ F z hx) hcut

/-- The original inverse-Klein segment between U-points crosses no original cut lift. -/
theorem component_kleinSegment_avoids_cut (F : Finset (Classes.Primitive Δ)) (z p q : ℍ)
    (hp : p ∈ cutComponent Δ F z) (hq : q ∈ cutComponent Δ F z)
    (t : Icc (0 : ℝ) 1) : kleinSegment p q t ∈ cutOpen Δ F := by
  intro hcut
  obtain ⟨L, hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hcut)
  obtain ⟨hLF, hxL⟩ := mem_iUnion.mp hL
  obtain ⟨c, hc, γ, rfl⟩ := hLF
  let P := liftFrame Δ c γ
  have he : boundaryAxisAffine P (klein (kleinSegment p q t)) = 0 :=
    (boundaryAxisAffine_zero_iff P _).mpr ((axisLift_eq_normalized Δ c γ).subset hxL)
  rw [klein_kleinSegment, cut_affine_combo _ _ _ _ _ (by ring)] at he
  have hs := same_strict_sign isPreconnected_connectedComponentIn
    (fun x : ℍ => boundaryAxisAffine P (klein x))
    ((boundaryAxisAffine P).continuous.comp continuous_klein).continuousOn
    (component_lineForm_ne_zero Δ F z c hc γ) p q hp hq
  rcases hs with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
  · have hpos := weighted_pos _ _ (1 - (t : ℝ)) t hp' hq'
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
    linarith
  · have hpos := weighted_pos _ _ (1 - (t : ℝ)) t (neg_pos.mpr hp') (neg_pos.mpr hq')
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
    linarith

/-- It stays in the very same connected component, not only in the cut complement. -/
theorem component_kleinSegment_mem (F : Finset (Classes.Primitive Δ)) (z p q : ℍ)
    (hp : p ∈ cutComponent Δ F z) (hq : q ∈ cutComponent Δ F z)
    (t : Icc (0 : ℝ) 1) : kleinSegment p q t ∈ cutComponent Δ F z := by
  let f := fun s : Icc (0 : ℝ) 1 => kleinSegment p q s
  have hf : Continuous f := (continuous_kleinSegment p).comp
    (continuous_const.prodMk continuous_id)
  have hpre : IsPreconnected (range f) := isPreconnected_range hf
  have hsub : range f ⊆ cutOpen Δ F := by
    rintro _ ⟨s, rfl⟩
    exact component_kleinSegment_avoids_cut Δ F z p q hp hq s
  have hpf : p ∈ range f := ⟨⟨0, by norm_num⟩, kleinSegment_zero p q⟩
  have hmem := hpre.subset_connectedComponentIn hpf hsub (mem_range_self t)
  change f t ∈ cutComponent Δ F p at hmem
  rw [← cutComponent_eq_of_mem Δ F z p hp] at hmem
  exact hmem

/-- Actual Euclidean convexity in the original Klein chart, from the real lift arrangement. -/
theorem component_klein_convex (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Convex ℝ (klein '' cutComponent Δ F z) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  let t : Icc (0 : ℝ) 1 := ⟨b, hb, by linarith⟩
  refine ⟨kleinSegment p q t, component_kleinSegment_mem Δ F z p q hp hq t, ?_⟩
  rw [klein_kleinSegment]
  have he : 1 - (t : ℝ) = a := by dsimp only [t]; linarith
  rw [he]

omit [IsCancelSMul Δ ℍ] in
/-- Closure is computed in the real open Klein chart, not in an invented completion. -/
theorem pieceDomain_eq_preimage_klein_closure
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    pieceDomain Δ F z = klein ⁻¹' closure (klein '' cutComponent Δ F z) := by
  rw [klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    continuous_klein, Set.preimage_image_eq _ klein_injective]
  rfl

omit [IsCancelSMul Δ ℍ] in
/-- Actual closure points have precisely the closed convex Klein image inside the open disk. -/
theorem pieceDomain_klein_image (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    klein '' pieceDomain Δ F z = ball (0 : ℂ) 1 ∩ closure (klein '' cutComponent Δ F z) := by
  rw [pieceDomain_eq_preimage_klein_closure, image_preimage_eq_inter_range]
  have hr : range klein = ball (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      simpa using klein_norm_lt_one x
    · intro hw
      exact ⟨kleinHomeomorph.symm ⟨w, hw⟩,
        congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw⟩)⟩
  rw [hr, inter_comm]

theorem pieceDomain_klein_convex (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Convex ℝ (klein '' pieceDomain Δ F z) := by
  rw [pieceDomain_klein_image]
  exact (convex_ball _ _).inter (component_klein_convex Δ F z).closure

variable [DiscreteTopology Δ]

/-- No additional interior is created by closing the genuine cut component. -/
theorem pieceDomain_interior_eq_component (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) : interior (pieceDomain Δ F z) = cutComponent Δ F z := by
  let S := klein '' cutComponent Δ F z
  have hopen : IsOpen S := klein_chart_openEmbedding.isOpenMap _ (cutComponent_open Δ F z)
  have hne : (interior S).Nonempty := by
    rw [hopen.interior_eq]
    exact ⟨klein z, ⟨z, mem_cutComponent Δ F z hz, rfl⟩⟩
  have he := (component_klein_convex Δ F z).interior_closure_eq_interior_of_nonempty_interior hne
  rw [pieceDomain_eq_preimage_klein_closure,
    ← klein_chart_openEmbedding.isOpenMap.preimage_interior_eq_interior_preimage continuous_klein,
    he, hopen.interior_eq, Set.preimage_image_eq _ klein_injective]

/-- The whole genuine component, including the empty-cut case, is the domain interior. -/
theorem pieceDomain_closure_interior (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) : closure (interior (pieceDomain Δ F z)) = pieceDomain Δ F z := by
  rw [pieceDomain_interior_eq_component Δ F z hz]
  rfl

end WP.Geometry.HyperbolicModel.FiniteCut
