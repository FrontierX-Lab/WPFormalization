import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneContourCosts
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Inward distance bounds in the original finite contour quotient. Each
cyclic label leg splits along the original label arc, including the seam.
Splitting genuine chains and taking their infimum gives the exact quotient
bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set Metric
namespace WP.V5.Brownian.TangentCoding

private theorem hit_arc_lower_floor (z : ℝ → ℝ) (hz : Continuous z) (s t a : ℝ)
    (ht : z t ≤ a) (hs : a ≤ z s) : ∃ u ∈ uIcc s t, z u = a ∧
      ∀ v ∈ uIcc s u, a ≤ z v := by
  let H := uIcc s t ∩ z ⁻¹' {a}
  have hCompact : IsCompact H := isCompact_uIcc.inter_right (isClosed_singleton.preimage hz)
  have ha : a ∈ uIcc (z s) (z t) := mem_uIcc_of_ge ht hs
  obtain ⟨w,hw,hwA⟩ := intermediate_value_uIcc hz.continuousOn ha
  obtain ⟨u,hu,hClosest⟩ := hCompact.exists_isMinOn ⟨w,hw,hwA⟩
    (continuous_const.dist continuous_id).continuousOn (f := fun v => dist s v)
  refine ⟨u,hu.1,hu.2,?_⟩
  intro v hv
  by_contra h
  have hvA : z v < a := lt_of_not_ge h
  have hvne : v ≠ u := by intro he; rw [he,hu.2] at hvA; exact (lt_irrefl _ hvA)
  have hCloser : dist s v < dist s u := by
    have hLe := Real.dist_left_le_of_mem_uIcc hv
    refine hLe.lt_of_ne ?_
    intro he
    rcases le_total s u with hsu | hus
    · rw [uIcc_of_le hsu] at hv
      rw [dist_comm s v,dist_comm s u,Real.dist_eq,Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hv.1),abs_of_nonneg (sub_nonneg.mpr hsu)] at he
      exact hvne (by linarith)
    · rw [uIcc_of_ge hus] at hv
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.2),
        abs_of_nonneg (sub_nonneg.mpr hus)] at he
      exact hvne (by linarith)
  have ha' : a ∈ uIcc (z s) (z v) := mem_uIcc_of_ge hvA.le hs
  obtain ⟨p,hp,hpa⟩ := intermediate_value_uIcc hz.continuousOn ha'
  have hpH : p ∈ H := ⟨uIcc_subset_uIcc_left hu.1 (uIcc_subset_uIcc_left hv hp),hpa⟩
  exact (not_lt_of_ge (hClosest hpH)) ((Real.dist_left_le_of_mem_uIcc hp).trans_lt hCloser)

private theorem intervalLeg_short_split_first (z : ℝ → ℝ) (hz : Continuous z) (s t m a : ℝ)
    (hm : m ∈ uIcc s t) (hM : ∀ u ∈ uIcc s t, z m ≤ z u)
    (ha : 0 ≤ a) (haM : a ≤ z s-z m) :
    ∃ u ∈ uIcc s t, intervalLabelCost z s u ≤ a ∧
      intervalLabelCost z u t ≤ z s + z t - 2 * z m - a := by
  obtain ⟨u,hu,huA,hFloor⟩ := hit_arc_lower_floor z hz s m (z s-a) (by linarith) (by linarith)
  have hu' := uIcc_subset_uIcc_left hm hu
  refine ⟨u,hu',?_⟩
  have hLeft : z s-a ≤ sInf (z '' uIcc s u) := by
    apply le_csInf ((show (uIcc s u).Nonempty from ⟨s,left_mem_uIcc⟩).image z)
    rintro _ ⟨v,hv,rfl⟩
    exact hFloor v hv
  have hRight : z m ≤ sInf (z '' uIcc u t) := by
    apply le_csInf ((show (uIcc u t).Nonempty from ⟨t,right_mem_uIcc⟩).image z)
    rintro _ ⟨v,hv,rfl⟩
    exact hM v (uIcc_subset_uIcc_right hu' hv)
  unfold intervalLabelCost
  change z s+z u-2*sInf (z '' uIcc s u) ≤ a ∧
    z u+z t-2*sInf (z '' uIcc u t) ≤ z s+z t-2*z m-a
  constructor <;> linarith

private theorem intervalLabelCost_swap (z : ℝ → ℝ) (s t : ℝ) :
    intervalLabelCost z s t = intervalLabelCost z t s := by
  unfold intervalLabelCost
  rw [uIcc_comm,add_comm]

/-- The original interval-label leg can be split at any prescribed distance
budget along the same contour. -/
theorem intervalLabelCost_original_split (z : ℝ → ℝ) (hz : Continuous z) (s t a : ℝ)
    (ha : 0 ≤ a) (haTop : a ≤ intervalLabelCost z s t) :
    ∃ u ∈ uIcc s t, intervalLabelCost z s u ≤ a ∧
      intervalLabelCost z u t ≤ intervalLabelCost z s t-a := by
  have hArc : (uIcc s t).Nonempty := ⟨s,left_mem_uIcc⟩
  obtain ⟨m,hm,hMin⟩ := isCompact_uIcc.exists_isMinOn hArc hz.continuousOn
  have hInf : sInf (z '' uIcc s t) = z m := by
    apply le_antisymm
    · exact csInf_le (isCompact_uIcc.image hz).bddBelow ⟨m,hm,rfl⟩
    · exact le_csInf (hArc.image z) (by rintro _ ⟨x,hx,rfl⟩; exact hMin hx)
  have hCost : intervalLabelCost z s t = z s + z t - 2 * z m := by
    unfold intervalLabelCost
    change z s + z t - 2 * sInf (z '' uIcc s t) = _
    rw [hInf]
  by_cases hSmall : a ≤ z s - z m
  · rw [hCost]
    exact intervalLeg_short_split_first z hz s t m a hm (fun _ hx => hMin hx) ha hSmall
  · let b := intervalLabelCost z s t-a
    have hb : 0 ≤ b := sub_nonneg.mpr haTop
    have hbM : b ≤ z t-z m := by dsimp [b]; rw [hCost]; linarith
    have he : uIcc t s = uIcc s t := uIcc_comm t s
    obtain ⟨u,hu,hU,hV⟩ := intervalLeg_short_split_first z hz t s m b
      (he.symm ▸ hm) (fun _ hv => hMin (he ▸ hv)) hb hbM
    refine ⟨u,he ▸ hu,?_⟩
    rw [intervalLabelCost_swap z s u, intervalLabelCost_swap z u t]
    exact ⟨hV.trans (by dsimp [b]; rw [hCost]; linarith), hU⟩

end WP.V5.Brownian.TangentCoding

namespace WP.V5.Brownian.TangentCoding

private def unrolledLabel (T : ℝ) (z : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ T then z u else z (u - T)

private def unrolledTime (T u : ℝ) : ℝ := if u ≤ T then u else u - T

private theorem continuous_unrolledLabel (T : ℝ) (z : ℝ → ℝ) (hz : Continuous z)
    (hSeam : z T = z 0) : Continuous (unrolledLabel T z) := by
  apply Continuous.if_le hz (hz.comp (continuous_id.sub continuous_const)) continuous_id continuous_const
  intro t ht
  change t = T at ht
  change z t = z (t-T)
  rw [ht,sub_self,hSeam]

private theorem unrolled_arc_spans_cut (T : ℝ) (z : ℝ → ℝ) (hSeam : z T = z 0)
    (l r : ℝ) (hl : l ≤ T) (hr : T ≤ r) :
    unrolledLabel T z '' Icc l r = z '' (Icc 0 (r-T) ∪ Icc l T) := by
  ext a
  constructor
  · rintro ⟨u,hu,rfl⟩
    by_cases huT : u ≤ T
    · exact ⟨u,Or.inr ⟨hu.1,huT⟩,ite_eq_left huT |>.symm⟩
    · exact ⟨u-T,Or.inl ⟨by linarith [not_le.mp huT],by linarith [hu.2]⟩,ite_eq_right huT |>.symm⟩
  · rintro ⟨u,⟨hu₀,hu₁⟩ | ⟨hu₀,hu₁⟩,rfl⟩
    · by_cases hZero : u = 0
      · subst u
        exact ⟨T,⟨hl,hr⟩,(ite_eq_left le_rfl).trans hSeam⟩
      · have hu : T < T+u := lt_add_of_pos_right _ (lt_of_le_of_ne hu₀ (Ne.symm hZero))
        refine ⟨T+u,⟨hl.trans hu.le, by linarith⟩,?_⟩
        rw [unrolledLabel,ite_eq_right hu.not_ge]
        congr 1
        ring
    · exact ⟨u,⟨hu₀,hu₁.trans hr⟩,ite_eq_left hu₁⟩

private theorem unrolledTime_mem (T : ℝ) {s t u : ℝ} (hs : s ≤ T)
    (ht : 0 ≤ t) (hu : u ∈ Icc t (T+s)) : unrolledTime T u ∈ Icc 0 T := by
  by_cases huT : u ≤ T
  · rw [unrolledTime,ite_eq_left huT]
    exact ⟨ht.trans hu.1,huT⟩
  · have h := not_le.mp huT
    rw [unrolledTime,ite_eq_right huT]
    exact ⟨by linarith,by linarith [hu.2]⟩

private theorem unrolledLabel_eq_label (T : ℝ) (z : ℝ → ℝ) (u : ℝ) :
    unrolledLabel T z u = z (unrolledTime T u) := by
  by_cases hu : u ≤ T <;> simp [unrolledLabel,unrolledTime,hu]

private theorem circleLabelCost_swap (T : ℝ) (z : ℝ → ℝ) (s t : Icc 0 T) :
    circleLabelCost T z s t = circleLabelCost T z t s := by
  simp only [circleLabelCost,uIcc_comm (s:ℝ) t,min_comm (s:ℝ) t,max_comm (s:ℝ) t,add_comm (z s) (z t)]

private theorem unrolled_arc_projected_cost (T : ℝ) (z : ℝ → ℝ) (hSeam : z T = z 0)
    (s t : Icc 0 T) (hst : (s:ℝ) ≤ t) (l r : Icc (t:ℝ) (T+s)) (hlr : (l:ℝ) ≤ r) :
    let p (u : Icc (t:ℝ) (T+s)) : Icc 0 T :=
      ⟨unrolledTime T u, unrolledTime_mem T s.property.2 t.property.1 u.property⟩
    circleLabelCost T z (p l) (p r) ≤ intervalLabelCost (unrolledLabel T z) l r := by
  intro p
  have hEqLabel (u : Icc (t:ℝ) (T+s)) : unrolledLabel T z u = z (p u) := unrolledLabel_eq_label T z u
  by_cases hrT : (r:ℝ) ≤ T
  · have hlT : (l:ℝ) ≤ T := hlr.trans hrT
    have hArc : unrolledLabel T z '' Icc (l:ℝ) r = z '' Icc (l:ℝ) r :=
      image_congr fun u hu => ite_eq_left (hu.2.trans hrT)
    have hL : (p l : ℝ) = l := ite_eq_left hlT
    have hR : (p r : ℝ) = r := ite_eq_left hrT
    have h := circleLabelCost_le_interval T z (p l) (p r)
    unfold intervalLabelCost at h ⊢
    change _ ≤ unrolledLabel T z l + unrolledLabel T z r -
      2 * sInf (unrolledLabel T z '' uIcc (l:ℝ) r)
    rw [hEqLabel l,hEqLabel r,uIcc_of_le hlr,hArc]
    change _ ≤ z (p l) + z (p r) - 2 * sInf (z '' uIcc (p l : ℝ) (p r : ℝ)) at h
    rw [hL,hR,uIcc_of_le hlr] at h
    simpa only [hL,hR] using h
  · by_cases hlT : (l:ℝ) ≤ T
    · have hLt : (T:ℝ) ≤ r := (not_le.mp hrT).le
      have hL : (p l : ℝ) = l := ite_eq_left hlT
      have hR : (p r : ℝ) = (r:ℝ)-T := ite_eq_right hrT
      have hOrd : (p r : ℝ) ≤ p l := by
        rw [hL,hR]
        have hr := r.property.2
        have hl := l.property.1
        linarith
      change z (p l)+z (p r)-2*max
          (sInf (z '' uIcc (p l:ℝ) (p r:ℝ)))
          (sInf (z '' (Icc 0 (min (p l:ℝ) (p r:ℝ)) ∪ Icc (max (p l:ℝ) (p r:ℝ)) T))) ≤
        unrolledLabel T z l + unrolledLabel T z r - 2 * sInf (unrolledLabel T z '' uIcc (l:ℝ) r)
      rw [hEqLabel l,hEqLabel r,uIcc_of_le hlr,unrolled_arc_spans_cut T z hSeam l r hlT hLt,
        min_eq_right hOrd,max_eq_left hOrd,hL,hR]
      linarith only [le_max_right (sInf (z '' uIcc (l:ℝ) ((r:ℝ)-T)))
        (sInf (z '' (Icc 0 ((r:ℝ)-T) ∪ Icc (l:ℝ) T)))]
    · have hL : (p l : ℝ) = (l:ℝ)-T := ite_eq_right hlT
      have hR : (p r : ℝ) = (r:ℝ)-T := ite_eq_right hrT
      have hArc : unrolledLabel T z '' Icc (l:ℝ) r = z '' Icc ((l:ℝ)-T) ((r:ℝ)-T) := by
        ext a
        constructor
        · rintro ⟨u,hu,rfl⟩
          have huv : ¬ u ≤ T := not_le.mpr ((not_le.mp hlT).trans_le hu.1)
          exact ⟨u-T,⟨sub_le_sub_right hu.1 _,sub_le_sub_right hu.2 _⟩,(ite_eq_right huv).symm⟩
        · rintro ⟨u,hu,rfl⟩
          have huT : ¬ u+T ≤ T := by have h := not_le.mp hlT; linarith [hu.1]
          refine ⟨u+T,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
          rw [unrolledLabel,ite_eq_right huT,add_sub_cancel_right]
      have h := circleLabelCost_le_interval T z (p l) (p r)
      unfold intervalLabelCost at h ⊢
      change _ ≤ unrolledLabel T z l + unrolledLabel T z r -
        2 * sInf (unrolledLabel T z '' uIcc (l:ℝ) r)
      rw [hEqLabel l,hEqLabel r,uIcc_of_le hlr,hArc]
      change _ ≤ z (p l) + z (p r) - 2 * sInf (z '' uIcc (p l : ℝ) (p r : ℝ)) at h
      rw [hL,hR,uIcc_of_le (sub_le_sub_right hlr _)] at h
      simpa only [hL,hR] using h

end WP.V5.Brownian.TangentCoding

namespace WP.V5.Brownian.TangentCoding

open scoped ENNReal

private theorem finiteProjection_dist_le_label (T : ℝ) (e z : ℝ → ℝ) (hz : Continuous z)
    (s t : Icc 0 T) : dist (finiteCodeProjection T e z s) (finiteCodeProjection T e z t) ≤
      circleLabelCost T z s t := by
  rw [← ENNReal.toReal_ofReal (circleLabelCost_nonneg T z hz s t)]
  exact codeProjection_dist_le _ _ _ s t

private theorem finiteProjection_seam (T : ℝ) (hT : 0 ≤ T) (e z : ℝ → ℝ) (hz : Continuous z)
    (hSeam : z T = z 0) :
    finiteCodeProjection T e z ⟨0,le_rfl,hT⟩ = finiteCodeProjection T e z ⟨T,hT,le_rfl⟩ := by
  let a : Icc 0 T := ⟨0,le_rfl,hT⟩
  let b : Icc 0 T := ⟨T,hT,le_rfl⟩
  apply dist_eq_zero.mp
  refine le_antisymm ((finiteProjection_dist_le_label T e z hz a b).trans ?_) dist_nonneg
  have hInf : sInf (z '' Icc 0 T) ≤ z 0 :=
    csInf_le (isCompact_Icc.image hz).bddBelow ⟨0,⟨le_rfl,hT⟩,rfl⟩
  change z 0+z T-2*max (sInf (z '' uIcc 0 T))
    (sInf (z '' (Icc 0 (min 0 T) ∪ Icc (max 0 T) T))) ≤ 0
  simp only [uIcc_of_le hT,min_eq_left hT,max_eq_right hT,Icc_self,image_union,image_singleton,
    hSeam,union_self,csInf_singleton,max_eq_right hInf]
  linarith

private theorem finiteProjection_split_ordered_label (T : ℝ) (e z : ℝ → ℝ) (hz : Continuous z)
    (hSeam : z T = z 0) (s t : Icc 0 T) (hst : (s:ℝ) ≤ t) (a : ℝ)
    (ha : 0 ≤ a) (haTop : a ≤ circleLabelCost T z s t) :
    ∃ v : FiniteCodeSpace T e z,
      dist (finiteCodeProjection T e z s) v ≤ a ∧
        dist v (finiteCodeProjection T e z t) ≤ circleLabelCost T z s t-a := by
  let d := circleLabelCost T z s t
  let P := finiteCodeProjection T e z
  have hT : 0 ≤ T := t.property.1.trans t.property.2
  by_cases hInner : sInf (z '' (Icc 0 (s:ℝ) ∪ Icc (t:ℝ) T)) ≤ sInf (z '' uIcc (s:ℝ) t)
  · have hd : d = intervalLabelCost z s t := by
      change z s+z t-2*max (sInf (z '' uIcc (s:ℝ) t))
        (sInf (z '' (Icc 0 (min (s:ℝ) t) ∪ Icc (max (s:ℝ) t) T))) =
        z s + z t - 2 * sInf (z '' uIcc (s:ℝ) t)
      rw [min_eq_left hst,max_eq_right hst,max_eq_left hInner]
    obtain ⟨u,hu,hLeft,hRight⟩ := intervalLabelCost_original_split z hz s t a ha (hd ▸ haTop)
    rw [uIcc_of_le hst] at hu
    let v : Icc 0 T := ⟨u,s.property.1.trans hu.1,hu.2.trans t.property.2⟩
    have hR : intervalLabelCost z v t ≤ d-a := by rw [hd]; exact hRight
    exact ⟨P v,(finiteProjection_dist_le_label T e z hz s v).trans
      ((circleLabelCost_le_interval T z s v).trans hLeft),(finiteProjection_dist_le_label T e z hz v t).trans
        ((circleLabelCost_le_interval T z v t).trans hR)⟩
  · let T' := T+(s:ℝ)
    have hTT' : T ≤ T' := le_add_of_nonneg_right s.property.1
    have htt' : (t:ℝ) ≤ T' := t.property.2.trans hTT'
    let l : Icc (t:ℝ) T' := ⟨t,le_rfl,htt'⟩
    let r : Icc (t:ℝ) T' := ⟨T',htt',le_rfl⟩
    let p (u : Icc (t:ℝ) T') : Icc 0 T :=
      ⟨unrolledTime T u,unrolledTime_mem T s.property.2 t.property.1 u.property⟩
    have hz' : Continuous (unrolledLabel T z) := continuous_unrolledLabel T z hz hSeam
    have hEnd : unrolledLabel T z T' = z s := by
      by_cases hS : (s:ℝ) = 0
      · have hEq : T' = T := by dsimp [T']; linarith
        rw [hEq,unrolledLabel,ite_eq_left le_rfl,hS,hSeam]
      · have ht0 : T < T' := by dsimp [T']; linarith [lt_of_le_of_ne s.property.1 (Ne.symm hS)]
        have he : T'-T = (s:ℝ) := by dsimp [T']; ring
        rw [unrolledLabel,ite_eq_right ht0.not_ge,he]
    have hd : d = intervalLabelCost (unrolledLabel T z) t T' := by
      change z s+z t-2*max (sInf (z '' uIcc (s:ℝ) t))
        (sInf (z '' (Icc 0 (min (s:ℝ) t) ∪ Icc (max (s:ℝ) t) T))) =
        unrolledLabel T z t + unrolledLabel T z T'-2*sInf (unrolledLabel T z '' uIcc (t:ℝ) T')
      have hTSub : T'-T = (s:ℝ) := by dsimp [T']; ring
      rw [min_eq_left hst,max_eq_right hst,max_eq_right (le_of_not_ge hInner),hEnd,uIcc_of_le htt',
        unrolled_arc_spans_cut T z hSeam t T' t.property.2 hTT',hTSub]
      rw [show unrolledLabel T z t = z t from ite_eq_left t.property.2]
      ring
    have hL : p l = t := Subtype.ext (ite_eq_left t.property.2)
    have hR : P (p r) = P s := by
      by_cases hS : (s:ℝ) = 0
      · have hEq : T' = T := by dsimp [T']; linarith
        have hs0 : s = (⟨0,le_rfl,hT⟩ : Icc 0 T) := Subtype.ext hS
        have hR' : p r = (⟨T,hT,le_rfl⟩ : Icc 0 T) := by
          apply Subtype.ext
          change unrolledTime T T' = T
          rw [hEq,unrolledTime,ite_eq_left le_rfl]
        rw [hs0,hR']
        exact (finiteProjection_seam T hT e z hz hSeam).symm
      · have ht0 : T < T' := by dsimp [T']; linarith [lt_of_le_of_ne s.property.1 (Ne.symm hS)]
        congr 1
        apply Subtype.ext
        change unrolledTime T T' = (s:ℝ)
        rw [unrolledTime,ite_eq_right ht0.not_ge]
        dsimp [T']
        ring
    let b := d-a
    obtain ⟨q,hq,hQL,hQR⟩ := intervalLabelCost_original_split _ hz' t T' b
      (sub_nonneg.mpr haTop) (by rw [← hd]; dsimp [b]; linarith)
    rw [uIcc_of_le htt'] at hq
    let u : Icc (t:ℝ) T' := ⟨q,hq⟩
    have hUp (i j : Icc (t:ℝ) T') (hi : (i:ℝ) ≤ j) :
        dist (P (p i)) (P (p j)) ≤ intervalLabelCost (unrolledLabel T z) i j :=
      (finiteProjection_dist_le_label T e z hz (p i) (p j)).trans
        (unrolled_arc_projected_cost T z hSeam s t hst i j hi)
    have hLT := (hUp l u hq.1).trans hQL
    have hRT := (hUp u r hq.2).trans hQR
    rw [hL,dist_comm] at hLT
    rw [hR,dist_comm,← hd] at hRT
    exact ⟨P (p u),hRT.trans (by dsimp [b]; linarith),hLT⟩

/-- An actual label leg can be split in the genuine finite quotient at
any prescribed distance budget, including a leg crossing the seam. -/
private theorem finiteProjection_split_original_label (T : ℝ) (e z : ℝ → ℝ) (hz : Continuous z)
    (hSeam : z T = z 0) (s t : Icc 0 T) (a : ℝ)
    (ha : 0 ≤ a) (haTop : a ≤ circleLabelCost T z s t) :
    ∃ v : FiniteCodeSpace T e z,
      dist (finiteCodeProjection T e z s) v ≤ a ∧
        dist v (finiteCodeProjection T e z t) ≤ circleLabelCost T z s t-a := by
  rcases le_total (s:ℝ) t with hst | hts
  · exact finiteProjection_split_ordered_label T e z hz hSeam s t hst a ha haTop
  · let d := circleLabelCost T z s t
    let b := d-a
    have hc : circleLabelCost T z t s = d := circleLabelCost_swap T z t s
    have hb : 0 ≤ b := sub_nonneg.mpr haTop
    have hbTop : b ≤ circleLabelCost T z t s := by rw [hc]; dsimp [b]; linarith
    obtain ⟨v,hL,hR⟩ := finiteProjection_split_ordered_label T e z hz hSeam t s hts b hb hbTop
    rw [hc,dist_comm] at hR
    rw [dist_comm] at hL
    exact ⟨v,hR.trans (by dsimp [b]; linarith),hL⟩

end WP.V5.Brownian.TangentCoding


open Set Metric
open scoped ENNReal
namespace WP.V5.Brownian.TangentCoding

private theorem split_codeChain {A : Type} (R : A → A → Prop) (cost : A → A → ℝ≥0∞)
    (fin : ∀ x y, cost x y ≠ ⊤)
    (hEdge : ∀ x y (a : ℝ), 0 ≤ a → a ≤ (cost x y).toReal →
      ∃ v : CodeQuotient R cost fin,
        dist (codeProjection R cost fin x) v ≤ a ∧
          dist v (codeProjection R cost fin y) ≤ (cost x y).toReal-a)
    {x y : A} {r : ℝ≥0∞} (chain : CodeChain R cost x y r) (hr : r ≠ ⊤) :
    ∀ a : ℝ, 0 ≤ a → a ≤ r.toReal →
      ∃ v : CodeQuotient R cost fin,
        dist (codeProjection R cost fin x) v ≤ a ∧ dist v (codeProjection R cost fin y) ≤ r.toReal-a := by
  let P := codeProjection R cost fin
  have short {x y : A} {r : ℝ≥0∞} (c : CodeChain R cost x y r) (hr : r ≠ ⊤) :
      dist (P x) (P y) ≤ r.toReal := by
    rw [codeProjection_dist]
    exact ENNReal.toReal_mono hr (chainEDistance_le R cost c)
  induction chain with
  | nil x =>
    intro a ha haT
    change a ≤ 0 at haT
    have he : a = 0 := le_antisymm haT ha
    subst a
    exact ⟨P x,by simp [P],by simp [P]⟩
  | @sameTreePoint x y hxy =>
    intro a ha haT
    change a ≤ 0 at haT
    have he : a = 0 := le_antisymm haT ha
    subst a
    exact ⟨P x,by simp [P],by simpa only [ENNReal.toReal_zero,sub_zero] using short (.sameTreePoint hxy) hr⟩
  | labelLeg x y => exact hEdge x y
  | @concat x y z r s c₁ c₂ ih₁ ih₂ =>
    intro a ha haT
    obtain ⟨hr',hs'⟩ := ENNReal.add_ne_top.mp hr
    rw [ENNReal.toReal_add hr' hs'] at haT ⊢
    by_cases hL : a ≤ r.toReal
    · obtain ⟨v,hx,hy⟩ := ih₁ hr' a ha hL
      refine ⟨v,hx,(dist_triangle v (P y) (P z)).trans ?_⟩
      linarith [short c₂ hs']
    · have hB : 0 ≤ a-r.toReal := sub_nonneg.mpr (le_of_not_ge hL)
      obtain ⟨v,hy,hz⟩ := ih₂ hs' (a-r.toReal) hB (by linarith)
      refine ⟨v,(dist_triangle (P x) (P y) v).trans ?_,?_⟩
      · linarith [short c₁ hr']
      · linarith
  | @reverse x y r c ih =>
    intro a ha haT
    obtain ⟨v,hx,hy⟩ := ih hr (r.toReal-a) (sub_nonneg.mpr haT) (by linarith)
    refine ⟨v,?_,?_⟩
    · rw [dist_comm]; linarith
    · simpa only [dist_comm] using hx

/-- Compactness of the closed balls upgrades splitting of each label leg
to exact splitting in the proper quotient metric. -/
theorem split_code_quotient {A : Type} (R : A → A → Prop) (cost : A → A → ℝ≥0∞)
    (fin : ∀ x y, cost x y ≠ ⊤) [ProperSpace (CodeQuotient R cost fin)]
    (hEdge : ∀ x y (a : ℝ), 0 ≤ a → a ≤ (cost x y).toReal →
      ∃ v : CodeQuotient R cost fin,
        dist (codeProjection R cost fin x) v ≤ a ∧
          dist v (codeProjection R cost fin y) ≤ (cost x y).toReal-a)
    (x y : A) (a : ℝ) (ha : 0 ≤ a) (hA : a ≤ dist (codeProjection R cost fin x) (codeProjection R cost fin y)) :
    ∃ v : CodeQuotient R cost fin,
      dist (codeProjection R cost fin x) v ≤ a ∧
        dist v (codeProjection R cost fin y) ≤ dist (codeProjection R cost fin x) (codeProjection R cost fin y)-a := by
  let P := codeProjection R cost fin
  let d := dist (P x) (P y)
  have hd : (chainEDistance R cost x y).toReal = d := rfl
  have hD : chainEDistance R cost x y ≠ ⊤ := ne_top_of_le_ne_top (fin x y) (chainEDistance_le_labelCost R cost x y)
  obtain ⟨v,hv,hNear⟩ := (isCompact_closedBall (P x) a).exists_isMinOn
    (show (closedBall (P x) a).Nonempty from ⟨P x,mem_closedBall_self ha⟩)
    (continuous_id.dist continuous_const).continuousOn (f := fun u => dist u (P y))
  refine ⟨v,by rwa [dist_comm (P x) v],?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hChainInfLt : chainEDistance R cost x y < ENNReal.ofReal (d+ε) := by
    rw [← ENNReal.ofReal_toReal hD, hd]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  rw [chainEDistance,iInf_lt_iff] at hChainInfLt
  obtain ⟨r,hr⟩ := hChainInfLt
  rw [iInf_lt_iff] at hr
  obtain ⟨c,hc⟩ := hr
  have hFin : r ≠ ⊤ := ne_top_of_lt hc
  have hAr : a ≤ r.toReal := hA.trans (ENNReal.toReal_mono hFin (chainEDistance_le R cost c))
  obtain ⟨u,hUL,hUR⟩ := split_codeChain R cost fin hEdge c hFin a ha hAr
  have hR : r.toReal ≤ d+ε := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hr
  have hUBall : u ∈ closedBall (P x) a := by simpa only [mem_closedBall,dist_comm u (P x)] using hUL
  exact (hNear hUBall).trans (hUR.trans (by linarith))

end WP.V5.Brownian.TangentCoding


namespace WP.V5.Brownian.TangentCoding

open scoped ENNReal

/-- The original finite contour quotient has the exact inward estimate used
for restricting to closed balls. This computation uses every actual label
leg and the actual quotient without needing a selected geodesic. -/
theorem actual_finiteContour_inward_point (T : ℝ) (e z : ℝ → ℝ) (hz : Continuous z)
    (hSeam : z T = z 0) (x y : FiniteCodeSpace T e z) (a : ℝ) (ha : 0 ≤ a) :
    ∃ v : FiniteCodeSpace T e z, dist x v ≤ a ∧ dist v y ≤ max 0 (dist x y-a) := by
  by_cases hxy : dist x y ≤ a
  · exact ⟨y,hxy,by rw [dist_self]; exact le_max_left _ _⟩
  have hA := (lt_of_not_ge hxy).le
  obtain ⟨s,rfl⟩ := finiteCodeProjection_surjective T e z x
  obtain ⟨t,rfl⟩ := finiteCodeProjection_surjective T e z y
  let hCompact : CompactSpace (FiniteCodeSpace T e z) := by
    apply isCompact_univ_iff.mp
    rw [← (finiteCodeProjection_surjective T e z).range_eq]
    exact isCompact_range (continuous_finiteCodeProjection T e z hz)
  have hEdge (s t : Icc 0 T) (a : ℝ) (ha : 0 ≤ a) (h : a ≤ (finiteCost T z s t).toReal) :
      ∃ v : FiniteCodeSpace T e z,
        dist (finiteCodeProjection T e z s) v ≤ a ∧
          dist v (finiteCodeProjection T e z t) ≤ (finiteCost T z s t).toReal-a := by
    unfold finiteCost at h ⊢
    rw [ENNReal.toReal_ofReal (circleLabelCost_nonneg T z hz s t)] at h ⊢
    exact finiteProjection_split_original_label T e z hz hSeam s t a ha h
  obtain ⟨v,hL,hR⟩ := split_code_quotient (finiteTreeSame T e) (finiteCost T z)
    (fun _ _ => ENNReal.ofReal_ne_top) hEdge s t a ha hA
  exact ⟨v,hL,hR.trans (le_max_right _ _)⟩

end WP.V5.Brownian.TangentCoding

namespace WP.V5.Brownian.TangentCoding

/-- The uncentred label readout after the actual cyclic shift of unit contour time. -/
def rotatedUnitContourLabels (r : ℝ) (z : ℝ → ℝ) (u : ℝ) : ℝ := unrolledLabel 1 z (r + u)

/-- The shifted original label path is continuous when the original terminal
and initial values agree. -/
theorem continuous_rotatedUnitContourLabels (r : ℝ) (z : ℝ → ℝ)
    (hz : Continuous z) (hSeam : z 1 = z 0) : Continuous (rotatedUnitContourLabels r z) :=
  (continuous_unrolledLabel 1 z hz hSeam).comp (continuous_const.add continuous_id)

private theorem contourImage_add (f : ℝ → ℝ) (r a b : ℝ) :
    (fun u => f (r + u)) '' Icc a b = f '' Icc (r + a) (r + b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨r + x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - r, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    exact congrArg f (show r + (x - r) = x by ring)

private theorem rotatedUnitContourLabels_image_left (r : ℝ) (z : ℝ → ℝ) (a b : ℝ)
    (h : r + b ≤ 1) :
    rotatedUnitContourLabels r z '' Icc a b = z '' Icc (r + a) (r + b) := by
  unfold rotatedUnitContourLabels
  rw [contourImage_add]
  exact image_congr fun x hx => ite_eq_left (hx.2.trans h)

private theorem rotatedUnitContourLabels_image_right (r : ℝ) (z : ℝ → ℝ) (a b : ℝ)
    (h : 1 < r + a) :
    rotatedUnitContourLabels r z '' Icc a b = z '' Icc (r + a - 1) (r + b - 1) := by
  unfold rotatedUnitContourLabels
  rw [contourImage_add]
  have hEq : unrolledLabel 1 z '' Icc (r + a) (r + b) =
      (fun x => z (-1 + x)) '' Icc (r + a) (r + b) := by
    apply image_congr
    intro x hx
    rw [unrolledLabel, ite_eq_right (h.trans_le hx.1).not_ge]
    congr 1
    ring
  have ha : -1 + (r + a) = r + a - 1 := by ring
  have hb : -1 + (r + b) = r + b - 1 := by ring
  rw [hEq, contourImage_add, ha, hb]

private theorem rotatedUnitContourLabels_image_cross (r : ℝ) (z : ℝ → ℝ)
    (hSeam : z 1 = z 0) (a b : ℝ) (ha : r + a ≤ 1) (hb : 1 ≤ r + b) :
    rotatedUnitContourLabels r z '' Icc a b = z '' (Icc 0 (r + b - 1) ∪ Icc (r + a) 1) := by
  unfold rotatedUnitContourLabels
  rw [contourImage_add, unrolled_arc_spans_cut 1 z hSeam _ _ ha hb]

private theorem circleLabelCost_ordered_unit (z : ℝ → ℝ) (s t : Icc (0 : ℝ) 1)
    (h : (s : ℝ) ≤ t) :
    circleLabelCost 1 z s t = z s + z t - 2 * max (sInf (z '' Icc (s : ℝ) t))
      (sInf (z '' (Icc 0 (s : ℝ) ∪ Icc (t : ℝ) 1))) := by
  change z s + z t - 2 * max (sInf (z '' uIcc (s : ℝ) t))
    (sInf (z '' (Icc 0 (min (s : ℝ) t) ∪ Icc (max (s : ℝ) t) 1))) = _
  rw [uIcc_of_le h, min_eq_left h, max_eq_right h]

private theorem circleLabelCost_rotate_ordered_unit (r : Icc (0 : ℝ) 1) (z : ℝ → ℝ)
    (hSeam : z 1 = z 0) (s t u v : Icc (0 : ℝ) 1) (hst : (s : ℝ) ≤ t)
    (hu : (u : ℝ) = unrolledTime 1 ((r : ℝ) + s))
    (hv : (v : ℝ) = unrolledTime 1 ((r : ℝ) + t)) :
    circleLabelCost 1 (rotatedUnitContourLabels r z) s t = circleLabelCost 1 z u v := by
  let L := rotatedUnitContourLabels r z
  have hs : L s = z u := (unrolledLabel_eq_label 1 z _).trans (congrArg z hu.symm)
  have ht : L t = z v := (unrolledLabel_eq_label 1 z _).trans (congrArg z hv.symm)
  have hEnd : (r : ℝ) + 1 - 1 = r := by ring
  have hStart : (r : ℝ) + 0 = r := add_zero _
  by_cases hT : (r : ℝ) + t ≤ 1
  · have hS : (r : ℝ) + s ≤ 1 := by linarith
    have hu' : (u : ℝ) = (r : ℝ) + s := hu.trans (ite_eq_left hS)
    have hv' : (v : ℝ) = (r : ℝ) + t := hv.trans (ite_eq_left hT)
    have hOrd : (u : ℝ) ≤ v := by rw [hu', hv']; linarith
    have hin : L '' Icc (s : ℝ) t = z '' Icc (u : ℝ) v := by
      rw [hu', hv']
      exact rotatedUnitContourLabels_image_left r z s t hT
    have hout : L '' (Icc 0 (s : ℝ) ∪ Icc (t : ℝ) 1) =
        z '' (Icc 0 (u : ℝ) ∪ Icc (v : ℝ) 1) := by
      rw [image_union, rotatedUnitContourLabels_image_left r z 0 s hS,
        rotatedUnitContourLabels_image_cross r z hSeam t 1 hT (by linarith [r.property.1]),
        hStart, hEnd, ← hu', ← hv', ← image_union, ← union_assoc,
        union_comm (Icc (r : ℝ) u) (Icc 0 (r : ℝ)),
        Icc_union_Icc_eq_Icc r.property.1 (by rw [hu']; linarith [s.property.1])]
    rw [circleLabelCost_ordered_unit L s t hst, circleLabelCost_ordered_unit z u v hOrd,
      hs, ht, hin, hout]
  · by_cases hS : (r : ℝ) + s ≤ 1
    · have hu' : (u : ℝ) = (r : ℝ) + s := hu.trans (ite_eq_left hS)
      have hv' : (v : ℝ) = (r : ℝ) + t - 1 := hv.trans (ite_eq_right hT)
      have hOrd : (v : ℝ) ≤ u := by rw [hu', hv']; linarith [s.property.1, t.property.2]
      have hvr : (v : ℝ) ≤ r := by rw [hv']; linarith [t.property.2]
      have hru : (r : ℝ) ≤ u := by rw [hu']; linarith [s.property.1]
      have hin : L '' Icc (s : ℝ) t = z '' (Icc 0 (v : ℝ) ∪ Icc (u : ℝ) 1) := by
        rw [hu', hv']
        exact rotatedUnitContourLabels_image_cross r z hSeam s t hS (not_le.mp hT).le
      have hout : L '' (Icc 0 (s : ℝ) ∪ Icc (t : ℝ) 1) = z '' Icc (v : ℝ) u := by
        rw [image_union, rotatedUnitContourLabels_image_left r z 0 s hS,
          rotatedUnitContourLabels_image_right r z t 1 (not_le.mp hT),
          hStart, hEnd, ← hu', ← hv', ← image_union, union_comm,
          Icc_union_Icc_eq_Icc hvr hru]
      rw [circleLabelCost_ordered_unit L s t hst, circleLabelCost_swap 1 z u v,
        circleLabelCost_ordered_unit z v u hOrd, hs, ht, hin, hout,
        add_comm (z u) (z v), max_comm]
    · have hu' : (u : ℝ) = (r : ℝ) + s - 1 := hu.trans (ite_eq_right hS)
      have hv' : (v : ℝ) = (r : ℝ) + t - 1 := hv.trans (ite_eq_right hT)
      have hOrd : (u : ℝ) ≤ v := by rw [hu', hv']; linarith
      have hvr : (v : ℝ) ≤ r := by rw [hv']; linarith [t.property.2]
      have hin : L '' Icc (s : ℝ) t = z '' Icc (u : ℝ) v := by
        rw [hu', hv']
        exact rotatedUnitContourLabels_image_right r z s t (not_le.mp hS)
      have hout : L '' (Icc 0 (s : ℝ) ∪ Icc (t : ℝ) 1) =
          z '' (Icc 0 (u : ℝ) ∪ Icc (v : ℝ) 1) := by
        rw [image_union, rotatedUnitContourLabels_image_cross r z hSeam 0 s
          (by simpa only [hStart] using r.property.2) (not_le.mp hS).le,
          rotatedUnitContourLabels_image_right r z t 1 (not_le.mp hT),
          hStart, hEnd, ← hu', ← hv', ← image_union, union_assoc,
          union_comm (Icc (r : ℝ) 1) (Icc (v : ℝ) r),
          Icc_union_Icc_eq_Icc hvr r.property.2]
      rw [circleLabelCost_ordered_unit L s t hst, circleLabelCost_ordered_unit z u v hOrd,
        hs, ht, hin, hout]

/-- The two primitive label arcs give exactly the same original cost after
cyclic rotation, including the duplicate contour endpoints. -/
theorem circleLabelCost_rotate_unit (r : Icc (0 : ℝ) 1) (z : ℝ → ℝ) (hSeam : z 1 = z 0)
    (s t u v : Icc (0 : ℝ) 1)
    (hu : (u : ℝ) = if (r : ℝ) + s ≤ 1 then (r : ℝ) + s else (r : ℝ) + s - 1)
    (hv : (v : ℝ) = if (r : ℝ) + t ≤ 1 then (r : ℝ) + t else (r : ℝ) + t - 1) :
    circleLabelCost 1 (rotatedUnitContourLabels r z) s t = circleLabelCost 1 z u v := by
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · exact circleLabelCost_rotate_ordered_unit r z hSeam s t u v h hu hv
  · rw [circleLabelCost_swap 1 (rotatedUnitContourLabels r z) s t, circleLabelCost_swap 1 z u v]
    exact circleLabelCost_rotate_ordered_unit r z hSeam t s v u h hv hu

/-- Read a rotated label using the actual two formulas for unit contour time. -/
theorem rotatedUnitContourLabels_apply (r : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    rotatedUnitContourLabels r z t = z (if r + t ≤ 1 then r + t else r + t - 1) :=
  unrolledLabel_eq_label 1 z (r + t)

/-- Only label values on the original physical unit contour enter its two arc costs. -/
theorem circleLabelCost_eqOn_unit {z Z : ℝ → ℝ} (h : EqOn z Z (Icc (0 : ℝ) 1))
    (s t : Icc (0 : ℝ) 1) : circleLabelCost 1 z s t = circleLabelCost 1 Z s t := by
  have hin : EqOn z Z (uIcc (s : ℝ) t) := by
    intro x hx
    exact h ⟨(le_min s.property.1 t.property.1).trans hx.1,
      hx.2.trans (max_le s.property.2 t.property.2)⟩
  have hout : EqOn z Z (Icc 0 (min (s : ℝ) t) ∪ Icc (max (s : ℝ) t) 1) := by
    intro x hx
    rcases hx with hl | hr
    · exact h ⟨hl.1, hl.2.trans ((min_le_left _ _).trans s.property.2)⟩
    · exact h ⟨s.property.1.trans ((le_max_left _ _).trans hr.1), hr.2⟩
  change z s + z t - 2 * max (sInf (z '' uIcc (s : ℝ) t))
      (sInf (z '' (Icc 0 (min (s : ℝ) t) ∪ Icc (max (s : ℝ) t) 1))) =
    Z s + Z t - 2 * max (sInf (Z '' uIcc (s : ℝ) t))
      (sInf (Z '' (Icc 0 (min (s : ℝ) t) ∪ Icc (max (s : ℝ) t) 1)))
  rw [h s.property, h t.property, hin.image_eq, hout.image_eq]

private theorem intervalLabelCost_ordered_value (z : ℝ → ℝ) {x y : ℝ} (h : x ≤ y) :
    intervalLabelCost z x y = z x + z y - 2 * sInf (z '' Icc x y) := by
  change z x + z y - 2 * sInf (z '' uIcc x y) = _
  rw [uIcc_of_le h]

private theorem contourIntervalFloor_concat (z : ℝ → ℝ) (hz : Continuous z)
    {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    sInf (z '' Icc r t) = min (sInf (z '' Icc r s)) (sInf (z '' Icc s t)) := by
  rw [← Icc_union_Icc_eq_Icc hrs hst, image_union]
  exact csInf_union (isCompact_Icc.image hz).bddBelow ((nonempty_Icc.mpr hrs).image z)
    (isCompact_Icc.image hz).bddBelow ((nonempty_Icc.mpr hst).image z)

/-- The rooted lifetime distance on an ordered contour arc attains the
rooted branch distance computed from the three original interval costs. -/
theorem intervalLabelCost_root_arc_minimum (z : ℝ → ℝ) (hz : Continuous z)
    {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    let u := (intervalLabelCost z r s + intervalLabelCost z r t - intervalLabelCost z s t) / 2
    (∃ x ∈ Icc s t, intervalLabelCost z r x = u) ∧
      ∀ x ∈ Icc s t, u ≤ intervalLabelCost z r x := by
  intro u
  let a := sInf (z '' Icc r s)
  let b := sInf (z '' Icc s t)
  have hu : u = z r - a - min a b + b := by
    dsimp only [u]
    rw [intervalLabelCost_ordered_value z hrs, intervalLabelCost_ordered_value z (hrs.trans hst),
      intervalLabelCost_ordered_value z hst, contourIntervalFloor_concat z hz hrs hst]
    change (z r + z s - 2 * a + (z r + z t - 2 * min a b) - (z s + z t - 2 * b)) / 2 = _
    ring
  obtain ⟨m, hm, hmMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst) hz.continuousOn
  have hbm : b = z m := by
    apply le_antisymm
    · exact csInf_le (isCompact_Icc.image hz).bddBelow ⟨m, hm, rfl⟩
    · exact le_csInf ((nonempty_Icc.mpr hst).image z) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hmMin hx)
  have has : a ≤ z s := csInf_le (isCompact_Icc.image hz).bddBelow ⟨s, ⟨hrs, le_rfl⟩, rfl⟩
  by_cases hab : a ≤ b
  · have hCost (x : ℝ) (hx : x ∈ Icc s t) : intervalLabelCost z r x = z r + z x - 2 * a := by
      have hInf : b ≤ sInf (z '' Icc s x) := csInf_le_csInf (isCompact_Icc.image hz).bddBelow
        ((nonempty_Icc.mpr hx.1).image z) (image_mono (Icc_subset_Icc_right hx.2))
      rw [intervalLabelCost_ordered_value z (hrs.trans hx.1),
        contourIntervalFloor_concat z hz hrs hx.1, min_eq_left (hab.trans hInf)]
    have hMin : u = z r + b - 2 * a := by
      rw [hu, min_eq_left hab]
      ring
    refine ⟨⟨m, hm, ?_⟩, ?_⟩
    · rw [hCost m hm, hMin, hbm]
    · intro x hx
      rw [hCost x hx, hMin, hbm]
      have hmx : z m ≤ z x := hmMin hx
      linarith only [hmx]
  · have hba : b < a := lt_of_not_ge hab
    have hMin : u = z r - a := by
      rw [hu, min_eq_right hba.le]
      ring
    obtain ⟨x, hx, hxValue, hxFloor⟩ := hit_arc_lower_floor z hz s m a
      (by rw [← hbm]; exact hba.le) has
    have hx' : x ∈ Icc s t := by
      rw [uIcc_of_le hm.1] at hx
      exact ⟨hx.1, hx.2.trans hm.2⟩
    have hxMin : a ≤ sInf (z '' Icc s x) := by
      refine le_csInf ((nonempty_Icc.mpr hx'.1).image z) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hxFloor y ((uIcc_of_le hx'.1).symm ▸ hy)
    refine ⟨⟨x, hx', ?_⟩, ?_⟩
    · rw [intervalLabelCost_ordered_value z (hrs.trans hx'.1),
        contourIntervalFloor_concat z hz hrs hx'.1, min_eq_left hxMin, hxValue, hMin]
      ring
    · intro y hy
      have hEnd : sInf (z '' Icc s y) ≤ z y :=
        csInf_le (isCompact_Icc.image hz).bddBelow ⟨y, ⟨hy.1, le_rfl⟩, rfl⟩
      have hLeft : min a (sInf (z '' Icc s y)) ≤ a := min_le_left _ _
      have hRight : min a (sInf (z '' Icc s y)) ≤ z y := (min_le_right _ _).trans hEnd
      rw [hMin, intervalLabelCost_ordered_value z (hrs.trans hy.1),
        contourIntervalFloor_concat z hz hrs hy.1]
      linarith

private theorem intervalLabelCost_negate_parameter (z : ℝ → ℝ) (s t : ℝ) :
    intervalLabelCost (fun x => z (-x)) (-s) (-t) = intervalLabelCost z s t := by
  change z (-(-s)) + z (-(-t)) - 2 * sInf ((fun x => z (-x)) '' uIcc (-s) (-t)) =
    z s + z t - 2 * sInf (z '' uIcc s t)
  rw [← image_image z (Neg.neg : ℝ → ℝ), image_neg_uIcc]
  simp only [neg_neg]

/-- The same original interval minimum holds when the distinguished root
is on the other side of the arc. -/
theorem intervalLabelCost_root_arc_minimum_of_ge (z : ℝ → ℝ) (hz : Continuous z)
    {r s t : ℝ} (hst : s ≤ t) (htr : t ≤ r) :
    let u := (intervalLabelCost z r s + intervalLabelCost z r t - intervalLabelCost z s t) / 2
    (∃ x ∈ Icc s t, intervalLabelCost z r x = u) ∧
      ∀ x ∈ Icc s t, u ≤ intervalLabelCost z r x := by
  intro u
  let Z : ℝ → ℝ := fun x => z (-x)
  have h := intervalLabelCost_root_arc_minimum Z (hz.comp continuous_neg)
    (neg_le_neg htr) (neg_le_neg hst)
  have hU : (intervalLabelCost Z (-r) (-t) + intervalLabelCost Z (-r) (-s) -
      intervalLabelCost Z (-t) (-s)) / 2 = u := by
    dsimp only [u, Z]
    rw [intervalLabelCost_negate_parameter, intervalLabelCost_negate_parameter,
      intervalLabelCost_negate_parameter, intervalLabelCost_swap z t s]
    ring
  rcases h with ⟨⟨m, hm, hmV⟩, hMin⟩
  refine ⟨⟨-m, ⟨by linarith [hm.2], by linarith [hm.1]⟩, ?_⟩, ?_⟩
  · have hmRead : intervalLabelCost Z (-r) m = intervalLabelCost z r (-m) := by
      simpa only [neg_neg] using intervalLabelCost_negate_parameter z r (-m)
    exact hmRead.symm.trans (hmV.trans hU)
  · intro x hx
    have hx' := hMin (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    exact hU.symm.trans_le (hx'.trans_eq (intervalLabelCost_negate_parameter z r x))

private theorem infimum_image_of_actual_minimum {X : Type*} (f : X → ℝ) (A : Set X) (v : ℝ)
    (h : (∃ x ∈ A, f x = v) ∧ ∀ x ∈ A, v ≤ f x) :
    sInf (f '' A) = v ∧ BddBelow (f '' A) := by
  obtain ⟨⟨x, hx, hxv⟩, hLower⟩ := h
  have hv : v ∈ f '' A := ⟨x, hx, hxv⟩
  have hBelow : BddBelow (f '' A) := ⟨v, by
    rintro _ ⟨y, hy, rfl⟩
    exact hLower y hy⟩
  refine ⟨le_antisymm (csInf_le hBelow hv) (le_csInf ⟨v, hv⟩ ?_), hBelow⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hLower y hy

private theorem contourFloor_at_zero_seam (e : ℝ → ℝ)
    (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x) {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : c ∈ Icc a b) (he : e c = 0) : sInf (e '' Icc a b) = 0 :=
  (infimum_image_of_actual_minimum e (Icc a b) 0
    ⟨⟨c, hc, he⟩, fun x hx => hE x ⟨ha.trans hx.1, hx.2.trans hb⟩⟩).1

private theorem contourDistance_from_zero_seam (e : ℝ → ℝ) (h0 : e 0 = 0)
    (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x) (t : Icc (0 : ℝ) 1) :
    intervalLabelCost e 0 t = e t := by
  rw [intervalLabelCost_ordered_value e t.property.1, h0,
    contourFloor_at_zero_seam e hE le_rfl t.property.2 ⟨le_rfl, t.property.1⟩ h0]
  ring

private theorem contourDistance_to_one_seam (e : ℝ → ℝ) (h1 : e 1 = 0)
    (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x) (t : Icc (0 : ℝ) 1) :
    intervalLabelCost e t 1 = e t := by
  rw [intervalLabelCost_ordered_value e t.property.2, h1,
    contourFloor_at_zero_seam e hE t.property.1 le_rfl ⟨t.property.2, le_rfl⟩ h1]
  ring

/-- The primitive lifetime distance from any root gives equal values on
both representatives of the actual contour seam. -/
theorem intervalLabelCost_unit_seam (e : ℝ → ℝ) (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x) (r : Icc (0 : ℝ) 1) :
    intervalLabelCost e r 1 = intervalLabelCost e r 0 := by
  rw [contourDistance_to_one_seam e h1 hE r, intervalLabelCost_swap e r 0,
    contourDistance_from_zero_seam e h0 hE r]

/-- The branchpoint formula for the actual contour arc that passes through
the seam, with the original root between the two other endpoints. -/
theorem intervalLabelCost_root_arc_floor_through_seam (e : ℝ → ℝ) (he : Continuous e)
    (h0 : e 0 = 0) (h1 : e 1 = 0) (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x)
    (r p q : Icc (0 : ℝ) 1) (hqr : (q : ℝ) ≤ r) (hrp : (r : ℝ) ≤ p) :
    sInf ((fun x => intervalLabelCost e r x) '' (Icc 0 (q : ℝ) ∪ Icc (p : ℝ) 1)) =
      (intervalLabelCost e r p + intervalLabelCost e r q - intervalLabelCost e p q) / 2 := by
  let f := intervalLabelCost e r
  obtain ⟨hl, hbl⟩ := infimum_image_of_actual_minimum f (Icc 0 (q : ℝ)) _
    (intervalLabelCost_root_arc_minimum_of_ge e he q.property.1 hqr)
  obtain ⟨hr, hbr⟩ := infimum_image_of_actual_minimum f (Icc (p : ℝ) 1) _
    (intervalLabelCost_root_arc_minimum e he hrp p.property.2)
  have hnL : (f '' Icc 0 (q : ℝ)).Nonempty := (nonempty_Icc.mpr q.property.1).image f
  have hnR : (f '' Icc (p : ℝ) 1).Nonempty := (nonempty_Icc.mpr p.property.2).image f
  change sInf (f '' (Icc 0 (q : ℝ) ∪ Icc (p : ℝ) 1)) = _
  rw [image_union, csInf_union hbl hnL hbr hnR, hl, hr]
  rw [intervalLabelCost_swap e r 0, contourDistance_from_zero_seam e h0 hE r,
    contourDistance_from_zero_seam e h0 hE q, contourDistance_to_one_seam e h1 hE r,
    contourDistance_to_one_seam e h1 hE p]
  rw [intervalLabelCost_swap e r q, intervalLabelCost_swap e p q]
  rw [intervalLabelCost_ordered_value e hqr, intervalLabelCost_ordered_value e hrp,
    intervalLabelCost_ordered_value e (hqr.trans hrp), contourIntervalFloor_concat e he hqr hrp]
  let a := sInf (e '' Icc (q : ℝ) r)
  let b := sInf (e '' Icc (r : ℝ) p)
  change min ((e r + (e q + e r - 2 * a) - e q) / 2)
      (((e r + e p - 2 * b) + e r - e p) / 2) =
    ((e r + e p - 2 * b) + (e q + e r - 2 * a) - (e q + e p - 2 * min a b)) / 2
  rcases le_total a b with hab | hba
  · rw [min_eq_right (by linarith), min_eq_left hab]
    ring
  · rw [min_eq_left (by linarith), min_eq_right hba]
    ring

/-- The rerooted height is the genuine original lifetime distance from the
chosen contour time, read along the original shifted contour. -/
def rerootedUnitContourLifetime (r : ℝ) (e : ℝ → ℝ) : ℝ → ℝ :=
  rotatedUnitContourLabels r (intervalLabelCost e r)

private theorem intervalLabelCost_reroot_ordered_unit (e : ℝ → ℝ) (he : Continuous e)
    (h0 : e 0 = 0) (h1 : e 1 = 0) (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x)
    (r s t u v : Icc (0 : ℝ) 1) (hst : (s : ℝ) ≤ t)
    (hu : (u : ℝ) = unrolledTime 1 ((r : ℝ) + s))
    (hv : (v : ℝ) = unrolledTime 1 ((r : ℝ) + t)) :
    intervalLabelCost (rerootedUnitContourLifetime r e) s t = intervalLabelCost e u v := by
  let f := intervalLabelCost e r
  let E := rotatedUnitContourLabels r f
  have hSeam : f 1 = f 0 := intervalLabelCost_unit_seam e h0 h1 hE r
  have hs : E s = f u := (unrolledLabel_eq_label 1 f _).trans (congrArg f hu.symm)
  have ht : E t = f v := (unrolledLabel_eq_label 1 f _).trans (congrArg f hv.symm)
  have hFloor : sInf (E '' Icc (s : ℝ) t) =
      (f u + f v - intervalLabelCost e u v) / 2 := by
    by_cases hT : (r : ℝ) + t ≤ 1
    · have hS : (r : ℝ) + s ≤ 1 := by linarith
      have hu' : (u : ℝ) = (r : ℝ) + s := hu.trans (ite_eq_left hS)
      have hv' : (v : ℝ) = (r : ℝ) + t := hv.trans (ite_eq_left hT)
      have hru : (r : ℝ) ≤ u := by rw [hu']; linarith [s.property.1]
      have huv : (u : ℝ) ≤ v := by rw [hu', hv']; linarith
      change sInf (rotatedUnitContourLabels r f '' Icc (s : ℝ) t) = _
      rw [rotatedUnitContourLabels_image_left r f s t hT, ← hu', ← hv']
      exact (infimum_image_of_actual_minimum f _ _
        (intervalLabelCost_root_arc_minimum e he hru huv)).1
    · by_cases hS : (r : ℝ) + s ≤ 1
      · have hu' : (u : ℝ) = (r : ℝ) + s := hu.trans (ite_eq_left hS)
        have hv' : (v : ℝ) = (r : ℝ) + t - 1 := hv.trans (ite_eq_right hT)
        have hru : (r : ℝ) ≤ u := by rw [hu']; linarith [s.property.1]
        have hvr : (v : ℝ) ≤ r := by rw [hv']; linarith [t.property.2]
        change sInf (rotatedUnitContourLabels r f '' Icc (s : ℝ) t) = _
        rw [rotatedUnitContourLabels_image_cross r f hSeam s t hS (not_le.mp hT).le,
          ← hu', ← hv']
        exact intervalLabelCost_root_arc_floor_through_seam e he h0 h1 hE r u v hvr hru
      · have hu' : (u : ℝ) = (r : ℝ) + s - 1 := hu.trans (ite_eq_right hS)
        have hv' : (v : ℝ) = (r : ℝ) + t - 1 := hv.trans (ite_eq_right hT)
        have huv : (u : ℝ) ≤ v := by rw [hu', hv']; linarith
        have hvr : (v : ℝ) ≤ r := by rw [hv']; linarith [t.property.2]
        change sInf (rotatedUnitContourLabels r f '' Icc (s : ℝ) t) = _
        rw [rotatedUnitContourLabels_image_right r f s t (not_le.mp hS), ← hu', ← hv']
        exact (infimum_image_of_actual_minimum f _ _
          (intervalLabelCost_root_arc_minimum_of_ge e he huv hvr)).1
  change intervalLabelCost E s t = _
  rw [intervalLabelCost_ordered_value E hst, hs, ht, hFloor]
  ring

/-- The ordinary lifetime distance read in the rerooted contour is the
original lifetime distance at the actual rotated times. -/
theorem intervalLabelCost_reroot_unit (e : ℝ → ℝ) (he : Continuous e)
    (h0 : e 0 = 0) (h1 : e 1 = 0) (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x)
    (r s t u v : Icc (0 : ℝ) 1)
    (hu : (u : ℝ) = if (r : ℝ) + s ≤ 1 then (r : ℝ) + s else (r : ℝ) + s - 1)
    (hv : (v : ℝ) = if (r : ℝ) + t ≤ 1 then (r : ℝ) + t else (r : ℝ) + t - 1) :
    intervalLabelCost (rerootedUnitContourLifetime r e) s t = intervalLabelCost e u v := by
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · exact intervalLabelCost_reroot_ordered_unit e he h0 h1 hE r s t u v h hu hv
  · rw [intervalLabelCost_swap (rerootedUnitContourLifetime r e) s t, intervalLabelCost_swap e u v]
    exact intervalLabelCost_reroot_ordered_unit e he h0 h1 hE r t s v u h hv hu

/-- The rerooted lifetime is a continuous nonnegative path with both
original unit-interval endpoints at its distinguished root. -/
theorem rerootedUnitContourLifetime_rooted (e : C(ℝ, ℝ))
    (h0 : e 0 = 0) (h1 : e 1 = 0) (hE : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x) (r : Icc (0 : ℝ) 1) :
    let E := rerootedUnitContourLifetime r e
    Continuous E ∧ E 0 = 0 ∧ E 1 = 0 ∧ ∀ x, 0 ≤ E x := by
  intro E
  let f := intervalLabelCost e r
  have hSeam : f 1 = f 0 := intervalLabelCost_unit_seam e h0 h1 hE r
  have hContinuous : Continuous f :=
    continuous_intervalLabelCost.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hrr : f r = 0 := by
    change intervalLabelCost e r r = 0
    rw [intervalLabelCost_ordered_value e le_rfl, Icc_self, image_singleton, csInf_singleton]
    ring
  have hE0 : E 0 = 0 := by
    change rotatedUnitContourLabels r f 0 = 0
    rw [rotatedUnitContourLabels_apply, add_zero, ite_eq_left r.property.2, hrr]
  refine ⟨continuous_rotatedUnitContourLabels r f hContinuous hSeam, hE0, ?_, ?_⟩
  · change rotatedUnitContourLabels r f 1 = 0
    rw [rotatedUnitContourLabels_apply]
    by_cases hr : (r : ℝ) = 0
    · have hf0 : f 0 = 0 := by rwa [hr] at hrr
      rw [hr, zero_add, ite_eq_left le_rfl, hSeam, hf0]
    · have hr' : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (Ne.symm hr)
      rw [ite_eq_right (show ¬ (r : ℝ) + 1 ≤ 1 by linarith), add_sub_cancel_right, hrr]
  · intro x
    change 0 ≤ rotatedUnitContourLabels r f x
    rw [rotatedUnitContourLabels_apply]
    exact intervalLabelCost_nonneg e e.continuous _ _

end WP.V5.Brownian.TangentCoding
