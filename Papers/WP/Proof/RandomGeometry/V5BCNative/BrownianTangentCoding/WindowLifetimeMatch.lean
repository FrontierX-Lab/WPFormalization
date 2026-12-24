import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowChainMatch

/-! The original joint lifetime event identifies the actual finite and plane
covariances. Across the two windows the middle excursion minimum is the
infimum of the two exterior lifetime tails. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

theorem finiteEndWindows_subset_duration {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    finiteEndWindows T a b ⊆ Icc 0 T := by
  rintro s (hs | hs)
  · exact ⟨hs.1,hs.2.trans (hab.le.trans hb)⟩
  · exact ⟨(ha.trans hab.le).trans hs.1,hs.2⟩

private theorem cov_bdd_at_nonnegative {f : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ u ∈ S, 0 ≤ f u) : BddBelow (f '' S) :=
  ⟨0, by rintro _ ⟨u,hu,rfl⟩; exact h u hu⟩

private theorem image_inf_eq_zero {f : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ u ∈ S, 0 ≤ f u) {x : ℝ} (hx : x ∈ S) (hf : f x = 0) :
    sInf (f '' S) = 0 := by
  have hm := csInf_le (cov_bdd_at_nonnegative h) (show f x ∈ f '' S from ⟨x,hx,rfl⟩)
  rw [hf] at hm
  refine le_antisymm hm (le_csInf ⟨f x,x,hx,rfl⟩ ?_)
  rintro _ ⟨u,hu,rfl⟩
  exact h u hu

private theorem lifetimeInterval_comm (s t : ℝ) :
    planeLifetimeInterval s t = planeLifetimeInterval t s := by
  simp only [planeLifetimeInterval,mul_comm,uIcc_comm,min_comm,max_comm]

/-- On the actual common endpoint windows, the CLG lifetime matching and
minimum identity identify the finite and plane covariance kernels. This
also covers the two finite representatives of plane time zero. -/
theorem endpoint_lifetimeCovariance_match {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (e X : ℝ → ℝ) (he : ∀ u ∈ Icc 0 T, 0 ≤ e u) (hX : ∀ u, 0 ≤ X u) (hX0 : X 0 = 0)
    (hPath : ∀ u ∈ finiteEndWindows T a b, e u = X (tangentTime T a u))
    (hMin : sInf (e '' Icc a b) = sInf (X '' (Iic (b-T) ∪ Ici a)))
    {s t : ℝ} (hs : s ∈ finiteEndWindows T a b) (ht : t ∈ finiteEndWindows T a b) :
    finiteLifetimeCovariance e s t =
    planeLifetimeCovariance X (tangentTime T a s) (tangentTime T a t) := by
  have hsame {s t : ℝ} (hs : s ∈ finiteEndWindows T a b) (ht : t ∈ finiteEndWindows T a b)
      (hSide : (s ≤ a ∧ t ≤ a) ∨ (a < s ∧ a < t)) (hSign : 0 ≤ (tangentTime T a s) * (tangentTime T a t)) :
      finiteLifetimeCovariance e s t = planeLifetimeCovariance X ((tangentTime T a s)) ((tangentTime T a t)) := by
    obtain ⟨hSub,hImage⟩ := windowLabelArc_dictionary hab hs ht
    rw [windowLabelArc,ite_eq_left hSide] at hSub hImage
    have he' : e '' uIcc s t = X '' uIcc ((tangentTime T a s)) ((tangentTime T a t)) := by
      rw [← hImage,image_image]
      exact image_congr fun u hu => hPath u (hSub hu)
    unfold finiteLifetimeCovariance planeLifetimeCovariance planeLifetimeInterval
    rw [ite_eq_left hSign]
    change sInf (e '' uIcc s t) = sInf (X '' uIcc ((tangentTime T a s)) ((tangentTime T a t)))
    rw [he']
  have hZero {s t : ℝ} (hs : s ∈ finiteEndWindows T a b) (ht : t ∈ finiteEndWindows T a b)
      (hZero : (tangentTime T a s) = 0 ∨ (tangentTime T a t) = 0) :
      finiteLifetimeCovariance e s t = planeLifetimeCovariance X ((tangentTime T a s)) ((tangentTime T a t)) := by
    have hf (u : ℝ) (hu : u ∈ uIcc s t) : 0 ≤ e u :=
      he u ⟨(le_min (finiteEndWindows_subset_duration ha hab hb hs).1
        (finiteEndWindows_subset_duration ha hab hb ht).1).trans hu.1,
        hu.2.trans (max_le (finiteEndWindows_subset_duration ha hab hb hs).2
          (finiteEndWindows_subset_duration ha hab hb ht).2)⟩
    have hF : sInf (e '' uIcc s t) = 0 := by
      rcases hZero with h | h
      · apply image_inf_eq_zero hf left_mem_uIcc
        rw [hPath s hs,h,hX0]
      · apply image_inf_eq_zero hf right_mem_uIcc
        rw [hPath t ht,h,hX0]
    have hP : planeLifetimeCovariance X ((tangentTime T a s)) ((tangentTime T a t)) = 0 := by
      rcases hZero with h | h
      · rw [h,planeLifetimeCovariance,planeLifetimeInterval,zero_mul,ite_eq_left le_rfl]
        exact image_inf_eq_zero (fun u _ => hX u) left_mem_uIcc hX0
      · rw [h,planeLifetimeCovariance,planeLifetimeInterval,mul_zero,ite_eq_left le_rfl]
        exact image_inf_eq_zero (fun u _ => hX u) right_mem_uIcc hX0
    exact hF.trans hP.symm
  have hCross {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc b T) :
      finiteLifetimeCovariance e s t = planeLifetimeCovariance X ((tangentTime T a s)) ((tangentTime T a t)) := by
    rcases hs.1.eq_or_lt with h | hS
    · exact hZero (Or.inl hs) (Or.inr ht) (Or.inl ((tangentTime_of_first hs).trans h.symm))
    rcases ht.2.eq_or_lt with h | hT
    · exact hZero (Or.inl hs) (Or.inr ht) (Or.inr (by rw [tangentTime_of_last hab ht,h,sub_self]))
    have hSign : ¬ 0 ≤ s * (t-T) := not_le_of_gt (mul_neg_of_pos_of_neg hS (sub_neg.mpr hT))
    rw [tangentTime_of_first hs,tangentTime_of_last hab ht,planeLifetimeCovariance,
      planeLifetimeInterval,ite_eq_right hSign,min_eq_right (by linarith),max_eq_left (by linarith)]
    have hFin : uIcc s t = Icc s a ∪ Icc a b ∪ Icc b t := by
      rw [uIcc_of_le (hs.2.trans (hab.le.trans ht.1)),Icc_union_Icc_eq_Icc hs.2 hab.le,
        Icc_union_Icc_eq_Icc (hs.2.trans hab.le) ht.1]
    have hPlane : Iic (t-T) ∪ Ici s = Icc s a ∪ (Iic (b-T) ∪ Ici a) ∪ Icc (b-T) (t-T) := by
      ext u
      simp only [mem_union,mem_Icc,mem_Iic,mem_Ici]
      constructor
      · rintro (h | h)
        · by_cases hB : u ≤ b-T
          · exact Or.inl (Or.inr (Or.inl hB))
          · exact Or.inr ⟨le_of_not_ge hB,h⟩
        · by_cases hA : a ≤ u
          · exact Or.inl (Or.inr (Or.inr hA))
          · exact Or.inl (Or.inl ⟨h,le_of_not_ge hA⟩)
      · rintro ((h | h | h) | h)
        · exact Or.inr h.1
        · exact Or.inl (h.trans (sub_le_sub_right ht.1 _))
        · exact Or.inr (hs.2.trans h)
        · exact Or.inl h.2
    have hLeft : e '' Icc s a = X '' Icc s a := by
      apply image_congr
      intro u hu
      have hU : u ∈ Icc 0 a := ⟨hs.1.trans hu.1,hu.2⟩
      rw [hPath u (Or.inl hU),tangentTime_of_first hU]
    have hRight : e '' Icc b t = X '' Icc (b-T) (t-T) := by
      let tr := OrderIso.addRight (-T)
      have ht' : tr '' Icc b t = Icc (b-T) (t-T) := by
        rw [tr.image_Icc]
        simp only [tr,OrderIso.addRight_apply,sub_eq_add_neg]
      rw [← ht',image_image]
      apply image_congr
      intro u hu
      have hU : u ∈ Icc b T := ⟨hu.1,hu.2.trans ht.2⟩
      change e u = X (u + -T)
      rw [hPath u (Or.inr hU),tangentTime_of_last hab hU,sub_eq_add_neg]
    have heLeft : BddBelow (e '' Icc s a) :=
      cov_bdd_at_nonnegative fun u hu => he u ⟨hs.1.trans hu.1,hu.2.trans (hab.le.trans hb)⟩
    have heMid : BddBelow (e '' Icc a b) :=
      cov_bdd_at_nonnegative fun u hu => he u ⟨ha.trans hu.1,hu.2.trans hb⟩
    have heRight : BddBelow (e '' Icc b t) :=
      cov_bdd_at_nonnegative fun u hu => he u ⟨(ha.trans hab.le).trans hu.1,hu.2.trans ht.2⟩
    have hA : (e '' Icc s a).Nonempty := (nonempty_Icc.mpr hs.2).image _
    have hB : (e '' Icc a b).Nonempty := (nonempty_Icc.mpr hab.le).image _
    have hC : (e '' Icc b t).Nonempty := (nonempty_Icc.mpr ht.1).image _
    have hOutside : (X '' (Iic (b-T) ∪ Ici a)).Nonempty :=
      ⟨X a,a,Or.inr self_mem_Ici,rfl⟩
    have hOutsideB : BddBelow (X '' (Iic (b-T) ∪ Ici a)) := cov_bdd_at_nonnegative fun u _ => hX u
    change sInf (e '' uIcc s t) = sInf (X '' (Iic (t-T) ∪ Ici s))
    rw [hFin,hPlane,image_union,image_union,image_union,image_union,
      csInf_union (heLeft.union heMid) (hA.mono subset_union_left) heRight hC,
      csInf_union heLeft hA heMid hB, ← hLeft, ← hRight,
      csInf_union (heLeft.union hOutsideB) (hA.mono subset_union_left) heRight hC,
      csInf_union heLeft hA hOutsideB hOutside,hMin]
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · apply hsame (Or.inl hs) (Or.inl ht) (Or.inl ⟨hs.2,ht.2⟩)
    rw [tangentTime_of_first hs,tangentTime_of_first ht]
    exact mul_nonneg hs.1 ht.1
  · exact hCross hs ht
  · unfold finiteLifetimeCovariance planeLifetimeCovariance at *
    rw [uIcc_comm s t,lifetimeInterval_comm ((tangentTime T a s)) ((tangentTime T a t))]
    exact hCross ht hs
  · apply hsame (Or.inr hs) (Or.inr ht) (Or.inr ⟨hab.trans_le hs.1,hab.trans_le ht.1⟩)
    rw [tangentTime_of_last hab hs,tangentTime_of_last hab ht]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs.2) (sub_nonpos.mpr ht.2)

theorem finiteEndWindows_mono {T a b A B : ℝ} (ha : a ≤ A) (hb : B ≤ b) :
    finiteEndWindows T a b ⊆ finiteEndWindows T A B := by
  rintro t (h | h)
  · exact Or.inl ⟨h.1,h.2.trans ha⟩
  · exact Or.inr ⟨hb.trans h.1,h.2⟩

theorem tangentTime_eq_of_nested_endWindows {T a b A B t : ℝ}
    (hAB : A < B) (ha : a ≤ A) (hb : B ≤ b) (ht : t ∈ finiteEndWindows T a b) :
    tangentTime T a t = tangentTime T A t := by
  have hab := ha.trans_lt (hAB.trans_le hb)
  rcases ht with ht | ht
  · rw [tangentTime_of_first ht,tangentTime_of_first (show t ∈ Icc 0 A from ⟨ht.1,ht.2.trans ha⟩)]
  · rw [tangentTime_of_last hab ht,tangentTime_of_last hAB
      (show t ∈ Icc B T from ⟨hb.trans ht.1,ht.2⟩)]

/-- The original common lifetime and label event identifies both localized
chain infima at any smaller, possibly asymmetric pair of stopping times. -/
theorem windowChainEDistance_match_from_source {T a b A B : ℝ}
    (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ T) (ha : a ≤ A) (hb : B ≤ b)
    (e z X Z : ℝ → ℝ) (he : ∀ u ∈ Icc 0 T, 0 ≤ e u) (hX : ∀ u, 0 ≤ X u) (hX0 : X 0 = 0)
    (hLife : ∀ u ∈ finiteEndWindows T A B, e u = X (tangentTime T A u))
    (hMiddle : sInf (e '' Icc A B) = sInf (X '' (Iic (B-T) ∪ Ici A)))
    (hLabel : ∀ u ∈ finiteEndWindows T A B, z u = Z (tangentTime T A u))
    (s t : finiteEndWindows T a b) :
    let hab := ha.trans_lt (hAB.trans_le hb)
    finiteWindowChainEDistance T a b e z s t =
      planeWindowChainEDistance T a b X Z (planeWindowTime hab s) (planeWindowTime hab t) := by
  intro hab
  have hSub := finiteEndWindows_mono (T := T) ha hb
  refine windowChainEDistance_match hab e z X Z ?_ ?_ s t
  · intro u v
    have hU := tangentTime_eq_of_nested_endWindows hAB ha hb u.property
    have hV := tangentTime_eq_of_nested_endWindows hAB ha hb v.property
    change e u + e v - 2 * finiteLifetimeCovariance e u v = 0 ↔
      X (tangentTime T a u) + X (tangentTime T a v) - 2 *
        planeLifetimeCovariance X (tangentTime T a u) (tangentTime T a v) = 0
    rw [hU,hV,endpoint_lifetimeCovariance_match hA hAB hB e X he hX hX0 hLife hMiddle
        (hSub u.property) (hSub v.property),hLife u (hSub u.property),hLife v (hSub v.property)]
  · intro u hu
    rw [tangentTime_eq_of_nested_endWindows hAB ha hb hu]
    exact hLabel u (hSub hu)

end WP.V5.Brownian.TangentCoding
