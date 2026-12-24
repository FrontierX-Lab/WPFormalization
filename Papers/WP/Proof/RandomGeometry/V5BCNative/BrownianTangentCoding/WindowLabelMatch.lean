import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredTangentCodeDistances

/-! The label costs in Curien–Le Gall's localized chains, on the literal
intervals of the finite excursion and the two-sided plane coding. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- The two endpoint intervals of the original finite contour. -/
def finiteEndWindows (T a b : ℝ) : Set ℝ := Icc 0 a ∪ Icc b T

/-- The two endpoint intervals lifted to signed plane contour time. -/
def planeEndWindows (T a b : ℝ) : Set ℝ := Icc 0 a ∪ Icc (b-T) 0

theorem tangentTime_of_first {T a t : ℝ} (h : t ∈ Icc 0 a) :
    tangentTime T a t = t := ite_eq_left h.2

theorem tangentTime_of_last {T a b t : ℝ} (hab : a < b) (h : t ∈ Icc b T) :
    tangentTime T a t = t-T := ite_eq_right (not_le_of_gt (hab.trans_le h.1))

theorem image_tangentTime_endWindows {T a b : ℝ} (hab : a < b) :
    tangentTime T a '' finiteEndWindows T a b = planeEndWindows T a b := by
  ext t
  constructor
  · rintro ⟨s, hs | hs, rfl⟩
    · rw [tangentTime_of_first hs]
      exact Or.inl hs
    · rw [tangentTime_of_last hab hs]
      exact Or.inr ⟨sub_le_sub_right hs.1 _, sub_nonpos.mpr hs.2⟩
  · rintro (ht | ht)
    · exact ⟨t, Or.inl ht, tangentTime_of_first ht⟩
    · have hT : t+T ∈ Icc b T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨t+T, Or.inr hT, (tangentTime_of_last hab hT).trans (add_sub_cancel_right _ _)⟩

/-- The finite localized label leg in [50, Lemma 5, (10)] uses the arc
through contour time zero when its endpoints lie in different windows. -/
def windowLabelArc (T a s t : ℝ) : Set ℝ :=
  if (s ≤ a ∧ t ≤ a) ∨ (a < s ∧ a < t) then uIcc s t
  else Icc 0 (min s t) ∪ Icc (max s t) T

def windowLabelCost (T a : ℝ) (z : ℝ → ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (z s + z t - 2 * sInf (z '' windowLabelArc T a s t))

private theorem windowLabelArc_comm (T a s t : ℝ) :
    windowLabelArc T a s t = windowLabelArc T a t s := by
  simp only [windowLabelArc,and_comm,uIcc_comm,min_comm,max_comm]

private theorem uIcc_subset_Icc_of_mem {a b s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : uIcc s t ⊆ Icc a b :=
  fun _ hw => ⟨(le_min hs.1 ht.1).trans hw.1, hw.2.trans (max_le hs.2 ht.2)⟩

private theorem windowArc_first_last {T a b s t : ℝ} (hab : a < b)
    (hs : s ∈ Icc 0 a) (ht : t ∈ Icc b T) :
    windowLabelArc T a s t = Icc 0 s ∪ Icc t T := by
  have hst := hs.2.trans (hab.le.trans ht.1)
  have hat := hab.trans_le ht.1
  have hSide : ¬ ((s ≤ a ∧ t ≤ a) ∨ (a < s ∧ a < t)) := by
    rintro (h | h)
    · exact (not_le_of_gt hat) h.2
    · exact (not_lt_of_ge hs.2) h.1
  rw [windowLabelArc, ite_eq_right hSide, min_eq_left hst, max_eq_right hst]

/-- The finite arc in (10) stays within the actual coding windows. Its
image under the two original time translations is the plane label interval. -/
theorem windowLabelArc_dictionary {T a b s t : ℝ} (hab : a < b)
    (hs : s ∈ finiteEndWindows T a b) (ht : t ∈ finiteEndWindows T a b) :
    windowLabelArc T a s t ⊆ finiteEndWindows T a b ∧
    tangentTime T a '' windowLabelArc T a s t =
      uIcc (tangentTime T a s) (tangentTime T a t) := by
  have hCross {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc b T) :
      windowLabelArc T a s t ⊆ finiteEndWindows T a b ∧
      tangentTime T a '' windowLabelArc T a s t =
        uIcc (tangentTime T a s) (tangentTime T a t) := by
    rw [windowArc_first_last hab hs ht, tangentTime_of_first hs, tangentTime_of_last hab ht,
      uIcc_of_ge ((sub_nonpos.mpr ht.2).trans hs.1)]
    constructor
    · exact union_subset (fun _ hu => Or.inl ⟨hu.1, hu.2.trans hs.2⟩)
        (fun _ hu => Or.inr ⟨ht.1.trans hu.1, hu.2⟩)
    · ext u
      constructor
      · rintro ⟨v, (hv | hv), rfl⟩
        · rw [tangentTime_of_first (show v ∈ Icc 0 a from ⟨hv.1, hv.2.trans hs.2⟩)]
          exact ⟨(sub_nonpos.mpr ht.2).trans hv.1, hv.2⟩
        · rw [tangentTime_of_last hab (show v ∈ Icc b T from ⟨ht.1.trans hv.1,hv.2⟩)]
          exact ⟨sub_le_sub_right hv.1 _, (sub_nonpos.mpr hv.2).trans hs.1⟩
      · intro hu
        by_cases h : 0 ≤ u
        · exact ⟨u, Or.inl ⟨h,hu.2⟩, tangentTime_of_first ⟨h,hu.2.trans hs.2⟩⟩
        · have hU : u+T ∈ Icc t T := ⟨by linarith [hu.1], by linarith⟩
          exact ⟨u+T, Or.inr hU, (tangentTime_of_last hab
            (show u+T ∈ Icc b T from ⟨ht.1.trans hU.1,hU.2⟩)).trans (add_sub_cancel_right _ _)⟩
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · have hSub := uIcc_subset_Icc_of_mem hs ht
    rw [windowLabelArc, ite_eq_left (Or.inl ⟨hs.2,ht.2⟩), tangentTime_of_first hs,
      tangentTime_of_first ht]
    refine ⟨fun _ hx => Or.inl (hSub hx), ?_⟩
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      rwa [tangentTime_of_first (hSub hv)]
    · exact fun hu => ⟨u,hu,tangentTime_of_first (hSub hu)⟩
  · exact hCross hs ht
  · rw [windowLabelArc_comm, uIcc_comm]
    exact hCross ht hs
  · have hSub := uIcc_subset_Icc_of_mem hs ht
    rw [windowLabelArc, ite_eq_left (Or.inr ⟨hab.trans_le hs.1,hab.trans_le ht.1⟩),
      tangentTime_of_last hab hs, tangentTime_of_last hab ht]
    refine ⟨fun _ hx => Or.inr (hSub hx), ?_⟩
    let f := OrderIso.addRight (-T)
    have he : tangentTime T a '' uIcc s t = f '' uIcc s t := by
      apply Set.image_congr
      intro u hu
      exact (tangentTime_of_last hab (hSub hu)).trans (sub_eq_add_neg _ _)
    rw [he, uIcc, f.image_Icc, f.map_inf, f.map_sup]
    rfl

/-- When the labels agree on the common windows, every localized finite
label leg has the exact two-sided plane cost. -/
theorem windowLabelCost_eq_planeCost {T a b : ℝ} (hab : a < b) (z Z : ℝ → ℝ)
    (h : ∀ t ∈ finiteEndWindows T a b, z t = Z (tangentTime T a t))
    {s t : ℝ} (hs : s ∈ finiteEndWindows T a b) (ht : t ∈ finiteEndWindows T a b) :
    windowLabelCost T a z s t = planeCost Z (tangentTime T a s) (tangentTime T a t) := by
  obtain ⟨hSub,hImage⟩ := windowLabelArc_dictionary hab hs ht
  have he : z '' windowLabelArc T a s t =
      Z '' uIcc (tangentTime T a s) (tangentTime T a t) := by
    rw [← hImage, image_image]
    exact Set.image_congr (fun u hu => h u (hSub hu))
  change ENNReal.ofReal (z s + z t - 2 * sInf (z '' windowLabelArc T a s t)) =
    ENNReal.ofReal (Z (tangentTime T a s) + Z (tangentTime T a t) -
      2 * sInf (Z '' uIcc (tangentTime T a s) (tangentTime T a t)))
  rw [he,h s hs,h t ht]

end WP.V5.Brownian.TangentCoding
