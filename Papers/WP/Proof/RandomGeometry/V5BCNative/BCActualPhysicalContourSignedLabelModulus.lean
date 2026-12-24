import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualContourSignedLabelJumps
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualContourFixedVertexLabelError
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLabelInterpolation

/-! The original reflected step-label convention has a small explicit modulus
at the clock mesh used by its continuous interpolation. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling RawOrdinaryContour

private theorem label_chain_dist_of_le (l : List ℝ) (K : ℝ)
    (h : l.IsChain (fun a b => |a - b| ≤ K)) :
    ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < l.length),
      |l[i]'(hij.trans_lt hj) - l[j]| ≤ ((j - i : ℕ) : ℝ) * K := by
  rw [List.isChain_iff_getElem] at h
  intro i j
  induction j with
  | zero =>
    intro hi hj
    have he : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    simp
  | succ j ih =>
    intro hij hj
    by_cases he : i = j + 1
    · subst i
      simp
    have hi : i ≤ j := by omega
    have hn : j < l.length := Nat.lt_of_succ_lt hj
    have h₁ := ih hi hn
    have h₂ := h j hj
    have hTri := abs_sub_le (l[i]'(hi.trans_lt hn)) l[j] l[j+1]
    have hCast : ((j + 1 - i : ℕ) : ℝ) = ((j - i : ℕ) : ℝ) + 1 := by
      rw [show j + 1 - i = (j - i) + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [hCast, add_mul, one_mul]
    linarith

private theorem label_chain_small_index_gap (l : List ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : l.IsChain (fun a b => |a - b| ≤ K))
    (i j : Fin l.length) (hij : i.val ≤ j.val + 4) (hji : j.val ≤ i.val + 4) :
    |l.get i - l.get j| ≤ 4 * K := by
  by_cases hle : i.val ≤ j.val
  · refine (label_chain_dist_of_le l K h i.val j.val hle j.isLt).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j.val - i.val ≤ 4 by omega)) hK
  · rw [abs_sub_comm]
    refine (label_chain_dist_of_le l K h j.val i.val (by omega) i.isLt).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val - j.val ≤ 4 by omega)) hK

private theorem actualOppositeContour_signedVisitLabels_eq (t : StrictFiniteTree 0) :
    (finiteContourOppositeVisits t.val).map
      (fun q => ((trace (.inl t.val) q.1).map Prod.snd).getD 0) =
      (finiteContourSignedVisitLabels t.val).reverse := by
  unfold finiteContourOppositeVisits finiteContourSignedVisitLabels finiteContourEdgeVisits
  rw [contourOppositeVisits_eq_reverse, List.map_map, ← List.map_reverse]
  rfl

/-- With all original angles above the cutoff, the scaled step label changes
by at most four consecutive jump bounds over the interpolation mesh. -/
theorem actualOrdinaryContourLabelValue_mesh_modulus (t : StrictFiniteTree 0)
    (a : ℝ) (ha : 0 < a) (haCut : a ≤ Real.pi / 2)
    (ht : t.val ∉ originalContourSmallAngleEvent a) (s u : I)
    (hsu : dist s u < 1 / ((t.val.1.numLeaves : ℝ) + 1)) :
    |actualOrdinaryContourLabelValue t s - actualOrdinaryContourLabelValue t u| ≤
      4 * (2 * (2 * Real.log (Real.pi / (2 * a)))) := by
  let D := (finiteContourOppositeVisits t.val).length
  let M := t.val.1.numLeaves
  let K := 2 * (2 * Real.log (Real.pi / (2 * a)))
  let v (r : I) : ℝ := (D : ℝ) * (unitInterval.symm r : ℝ)
  have hD : 0 < D := finiteContourOppositeVisits_length_pos t.val
  have hDr : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDK : (D : ℝ) ≤ 4 * ((M : ℝ) + 1) := by
    rw [show D = 4 * M - 2 by
      rw [show D = (finiteContourOppositeVisits t.val).length from rfl,
        finiteContourOppositeVisits_length, finiteContourEdgeVisits_length]]
    have hM : 0 < M := t.val.1.numLeaves_pos
    exact_mod_cast (show 4 * M - 2 ≤ 4 * (M + 1) by omega)
  have hRange (r : I) : ⌈v r⌉₊ - 1 < D := by
    have hv : v r ≤ (D : ℝ) := by
      simpa only [v, mul_one] using
        mul_le_mul_of_nonneg_left (unitInterval.symm r).property.2 hDr.le
    have hCeil := Nat.ceil_le.mpr hv
    omega
  have hClock : |v s - v u| < 4 := by
    change |(s : ℝ) - (u : ℝ)| < 1 / ((M : ℝ) + 1) at hsu
    have hClose : (D : ℝ) * |(s : ℝ) - (u : ℝ)| < 4 := by
      calc
        _ < (D : ℝ) * (1 / ((M : ℝ) + 1)) := mul_lt_mul_of_pos_left hsu hDr
        _ = (D : ℝ) / ((M : ℝ) + 1) := by rw [mul_one_div]
        _ ≤ 4 := (div_le_iff₀ (by positivity : 0 < (M : ℝ) + 1)).mpr hDK
    change |(D : ℝ) * (1 - (s : ℝ)) - (D : ℝ) * (1 - (u : ℝ))| < 4
    rw [show (D : ℝ) * (1 - (s : ℝ)) - (D : ℝ) * (1 - (u : ℝ)) =
      -(D : ℝ) * ((s : ℝ) - (u : ℝ)) by ring, abs_mul, abs_neg, abs_of_pos hDr]
    exact hClose
  have hCeil (x y : ℝ) (hxy : x - y < 4) : ⌈x⌉₊ ≤ ⌈y⌉₊ + 4 := by
    apply Nat.ceil_le.mpr
    push_cast
    have hY := Nat.le_ceil y
    linarith
  have hUpper : ⌈v s⌉₊ - 1 ≤ (⌈v u⌉₊ - 1) + 4 := by
    have h := hCeil _ _ ((le_abs_self _).trans_lt hClock)
    omega
  have hLower : ⌈v u⌉₊ - 1 ≤ (⌈v s⌉₊ - 1) + 4 := by
    rw [abs_sub_comm] at hClock
    have h := hCeil _ _ ((le_abs_self _).trans_lt hClock)
    omega
  let l := (finiteContourOppositeVisits t.val).map
    (fun q => ((trace (.inl t.val) q.1).map Prod.snd).getD 0)
  have hLen : l.length = D := List.length_map _
  have hAt (r : I) : actualOrdinaryContourLabelValue t r =
      l.get ⟨⌈v r⌉₊ - 1, hLen ▸ hRange r⟩ := by
    change actualOppositeContourEdgeLabel t (⌈v r⌉₊ - 1) = _
    simp only [actualOppositeContourEdgeLabel, finiteOppositeVisitAt,
      List.getElem?_eq_getElem (hRange r), Option.getD_some, l,
      List.get_eq_getElem, List.getElem_map]
  have hK : 0 ≤ K := by
    have hLog : 0 ≤ Real.log (Real.pi / (2 * a)) :=
      Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
    dsimp [K]
    positivity
  have hChain : l.IsChain (fun x y => |x - y| ≤ K) := by
    rw [show l = (finiteContourSignedVisitLabels t.val).reverse from
      actualOppositeContour_signedVisitLabels_eq t, List.isChain_reverse]
    simpa only [abs_sub_comm] using
      actual_contour_consecutive_signed_labels_le_log a ha t.val haCut ht
  rw [hAt s, hAt u]
  exact label_chain_small_index_gap l K hK hChain _ _ hUpper hLower

/-- Under the actual angle cutoff the sampled continuous label and the
raw fixed-vertex path differ by at most five consecutive jump bounds. -/
theorem actual_raw_label_interpolation_error_le_of_smallAngles (n : ℕ)
    (t : StrictFiniteTree 0) (hSize : t.val.1.numLeaves = n)
    (a : ℝ) (ha : 0 < a) (haCut : a ≤ Real.pi / 2)
    (ht : t.val ∉ originalContourSmallAngleEvent a) :
    dist (ofContinuous (continuousActualOrdinaryLabelPath n t)) (actualScaledLabels n t) ≤
      5 * (((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * (2 * (2 * Real.log (Real.pi / (2 * a))))) := by
  let b := ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))
  let K := 2 * Real.log (Real.pi / (2 * a))
  have hb : 0 ≤ b := by positivity
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith)))
  have hInterp := continuous_actual_ordinary_label_error n t (4 * (b * (2 * K))) (by
    intro s u hsu
    rw [← hSize] at hsu
    have h := actualOrdinaryContourLabelValue_mesh_modulus t a ha haCut ht s u hsu
    change |b * (actualOrdinaryContourLabelValue t s - actualOrdinaryContourLabelValue t u)| ≤ _
    rw [abs_mul, abs_of_nonneg hb]
    calc
      _ ≤ b * (4 * (2 * K)) := mul_le_mul_of_nonneg_left h hb
      _ = _ := by ring)
  change dist _ _ ≤ 5 * (b * (2 * K))
  refine (label_dist_le_iff _ _ _ (by positivity)).mpr ?_
  intro s
  rw [ofContinuous_eval]
  have h₁ := hInterp s
  have h₂ := actual_scaled_raw_and_ordinary_label_difference n a ha haCut t ht s
  rw [abs_sub_comm] at h₂
  have h₃ := abs_sub_le (continuousActualOrdinaryLabelPath n t s)
    (b * actualOrdinaryContourLabelValue t s) ((actualScaledLabels n t).eval s)
  change |continuousActualOrdinaryLabelPath n t s - b * actualOrdinaryContourLabelValue t s| ≤
    4 * (b * (2 * K)) at h₁
  change |b * actualOrdinaryContourLabelValue t s - (actualScaledLabels n t).eval s| ≤ b * K at h₂
  linarith [mul_nonneg hb hK]

end WP.V5.Brownian.BC
