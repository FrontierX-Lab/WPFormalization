import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeCovariance

/-! The original two-sided lifetime minimum is positive semidefinite,
including at pairs which use the exterior arcs across the root. -/

noncomputable section

set_option autoImplicit false

open Set

namespace WP.V5.Brownian.TangentCoding

private theorem planeIntervals_cover {s u t : ℝ} (hs : s ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0) :
    planeLifetimeInterval s t ⊆ planeLifetimeInterval s u ∪ planeLifetimeInterval u t := by
  have hNeg {a b : ℝ} (ha : a < 0) (hb : b < 0) : planeLifetimeInterval a b = uIcc a b :=
    ite_eq_left (mul_nonneg_of_nonpos_of_nonpos ha.le hb.le)
  have hPos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : planeLifetimeInterval a b = uIcc a b :=
    ite_eq_left (mul_nonneg ha.le hb.le)
  have hNP {a b : ℝ} (ha : a < 0) (hb : 0 < b) : planeLifetimeInterval a b = Iic a ∪ Ici b := by
    rw [planeLifetimeInterval, ite_eq_right (not_le_of_gt (mul_neg_of_neg_of_pos ha hb)),
      min_eq_left (ha.le.trans hb.le), max_eq_right (ha.le.trans hb.le)]
  have hPN {a b : ℝ} (ha : 0 < a) (hb : b < 0) : planeLifetimeInterval a b = Iic b ∪ Ici a := by
    rw [planeLifetimeInterval, ite_eq_right (not_le_of_gt (mul_neg_of_pos_of_neg ha hb)),
      min_eq_right (hb.le.trans ha.le), max_eq_left (hb.le.trans ha.le)]
  rcases lt_or_gt_of_ne hs with hs | hs <;> rcases lt_or_gt_of_ne hu with hu | hu <;>
    rcases lt_or_gt_of_ne ht with ht | ht
  · rw [hNeg hs ht, hNeg hs hu, hNeg hu ht]
    exact uIcc_subset_uIcc_union_uIcc
  · rw [hNP hs ht, hNeg hs hu, hNP hu ht]
    rintro v (hv | hv)
    · rcases le_or_gt v u with h | h
      · exact Or.inr (Or.inl h)
      · apply Or.inl
        rw [uIcc_of_ge (h.le.trans hv)]
        exact ⟨h.le, hv⟩
    · exact Or.inr (Or.inr hv)
  · rw [hNeg hs ht, hNP hs hu, hPN hu ht]
    intro v hv
    rcases le_total s t with h | h
    · exact Or.inr (Or.inl (hv.2.trans_eq (max_eq_right h)))
    · exact Or.inl (Or.inl (hv.2.trans_eq (max_eq_left h)))
  · rw [hNP hs ht, hNP hs hu, hPos hu ht]
    rintro v (hv | hv)
    · exact Or.inl (Or.inl hv)
    · rcases le_or_gt u v with h | h
      · exact Or.inl (Or.inr h)
      · apply Or.inr
        rw [uIcc_of_ge (hv.trans h.le)]
        exact ⟨hv, h.le⟩
  · rw [hPN hs ht, hPN hs hu, hNeg hu ht]
    rintro v (hv | hv)
    · rcases le_or_gt v u with h | h
      · exact Or.inl (Or.inl h)
      · apply Or.inr
        rw [uIcc_of_le (h.le.trans hv)]
        exact ⟨h.le, hv⟩
    · exact Or.inl (Or.inr hv)
  · rw [hPos hs ht, hPN hs hu, hNP hu ht]
    intro v hv
    rcases le_total s t with h | h
    · exact Or.inl (Or.inr ((min_eq_left h).symm.trans_le hv.1))
    · exact Or.inr (Or.inr ((min_eq_right h).symm.trans_le hv.1))
  · rw [hPN hs ht, hPos hs hu, hPN hu ht]
    rintro v (hv | hv)
    · exact Or.inr (Or.inl hv)
    · rcases le_or_gt u v with h | h
      · exact Or.inr (Or.inr h)
      · apply Or.inl
        rw [uIcc_of_le (hv.trans h.le)]
        exact ⟨hv, h.le⟩
  · rw [hPos hs ht, hPos hs hu, hPos hu ht]
    exact uIcc_subset_uIcc_union_uIcc

theorem planeLifetimeInterval_nonempty (s t : ℝ) : (planeLifetimeInterval s t).Nonempty := by
  unfold planeLifetimeInterval
  split
  · exact nonempty_uIcc
  · exact ⟨min s t, Or.inl self_mem_Iic⟩

theorem planeLifetimeCovariance_comm (X : C(ℝ, ℝ)) (s t : ℝ) :
    planeLifetimeCovariance X s t = planeLifetimeCovariance X t s := by
  change sInf (X '' planeLifetimeInterval s t) = sInf (X '' planeLifetimeInterval t s)
  simp only [planeLifetimeInterval, mul_comm s t, uIcc_comm s t, min_comm s t, max_comm s t]

theorem planeLifetimeCovariance_nonneg (X : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u) (s t : ℝ) :
    0 ≤ planeLifetimeCovariance X s t := by
  change 0 ≤ sInf (X '' planeLifetimeInterval s t)
  refine le_csInf ((planeLifetimeInterval_nonempty s t).image X) ?_
  rintro _ ⟨u, _, rfl⟩
  exact hX u

private theorem planeLifetimeCovariance_zero (X : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u) (h0 : X 0 = 0) (t : ℝ) :
    planeLifetimeCovariance X 0 t = 0 := by
  apply le_antisymm ?_ (planeLifetimeCovariance_nonneg X hX 0 t)
  change sInf (X '' planeLifetimeInterval 0 t) ≤ 0
  rw [planeLifetimeInterval, ite_eq_left (show 0 ≤ (0 : ℝ) * t by simp)]
  exact csInf_le (isCompact_uIcc.image X.continuous).bddBelow ⟨0, left_mem_uIcc, h0⟩

/-- The rooted plane lifetime covariance has the ancestor minimum inequality. -/
theorem planeLifetimeCovariance_min_le (X : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u) (h0 : X 0 = 0) (s u t : ℝ) :
    min (planeLifetimeCovariance X s u) (planeLifetimeCovariance X u t) ≤ planeLifetimeCovariance X s t := by
  by_cases hs : s = 0
  · subst s
    rw [planeLifetimeCovariance_zero X hX h0, planeLifetimeCovariance_zero X hX h0]
    exact min_le_left _ _
  by_cases ht : t = 0
  · subst t
    rw [planeLifetimeCovariance_comm X u 0, planeLifetimeCovariance_comm X s 0,
      planeLifetimeCovariance_zero X hX h0, planeLifetimeCovariance_zero X hX h0]
    exact min_le_right _ _
  by_cases hu : u = 0
  · subst u
    rw [planeLifetimeCovariance_comm X s 0, planeLifetimeCovariance_zero X hX h0,
      planeLifetimeCovariance_zero X hX h0, min_self]
    exact planeLifetimeCovariance_nonneg X hX s t
  change _ ≤ sInf (X '' planeLifetimeInterval s t)
  refine le_csInf ((planeLifetimeInterval_nonempty s t).image X) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hBound (a b : ℝ) : BddBelow (X '' planeLifetimeInterval a b) := ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact hX τ⟩
  rcases planeIntervals_cover hs hu ht hv with hv | hv
  · exact (min_le_left _ _).trans (csInf_le (hBound s u) ⟨v, hv, rfl⟩)
  · exact (min_le_right _ _).trans (csInf_le (hBound u t) ⟨v, hv, rfl⟩)

/-- The exact finite covariance of the original plane Gaussian labels. -/
def planeSnakeCovariance (X : C(ℝ, ℝ)) (J : Finset ℝ) : Matrix J J ℝ :=
  Matrix.of (fun s t => planeLifetimeCovariance X s t)

theorem planeSnakeCovariance_posSemidef (X : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u) (h0 : X 0 = 0) (J : Finset ℝ) :
    (planeSnakeCovariance X J).PosSemidef := by
  refine covarianceMatrix_posSemidef_of_min _ ?_ ?_ ?_
  · exact fun s t => planeLifetimeCovariance_nonneg X hX s t
  · exact fun s t => planeLifetimeCovariance_comm X s t
  · exact fun s u t => planeLifetimeCovariance_min_le X hX h0 s u t

theorem planeLifetimeCovariance_self (X : C(ℝ, ℝ)) (s : ℝ) : planeLifetimeCovariance X s s = X s := by
  change sInf (X '' planeLifetimeInterval s s) = X s
  rw [planeLifetimeInterval, ite_eq_left (mul_self_nonneg s), uIcc_self, image_singleton, csInf_singleton]

end WP.V5.Brownian.TangentCoding
