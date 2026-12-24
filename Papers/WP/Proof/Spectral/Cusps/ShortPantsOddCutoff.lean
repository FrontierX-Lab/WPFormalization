import Papers.WP.Proof.Geometry.ActualFiniteCutMetricDoubleStructure

/-! The paper's genuine two-sided distance cutoff on the original metric
double. The cross-seam Lipschitz bound uses the actual glued distance. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Metric Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C

local notation "L[" h "]" => finiteCutDoubleLeft Δ F z h
local notation "R[" h "]" => finiteCutDoubleRight Δ F z h
local notation "D[" h "]" => finiteCutMetricDouble Δ F z h
local notation "S[" h "]" => finiteCutDoubleSwap Δ F z h

/-- The signed cutoff on the actual double agrees with capped distance to
the entire true boundary on the left and its negative on the right. -/
theorem exists_finiteCut_signed_distance_cutoff
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty) :
    ∃ f : D[hB] → ℝ, LipschitzWith 1 f ∧
      (∀ p, f (L[hB] p) = min 1 (infDist p B)) ∧
      (∀ p, f (R[hB] p) = -min 1 (infDist p B)) ∧
      (∀ x, f (S[hB] x) = -f x) ∧ (∀ x, |f x| ≤ 1) := by
  classical
  let : Nonempty B := hB.to_subtype
  let d (p : Space Γ C) := min 1 (infDist p B)
  have hcover : range L[hB] ∪ range R[hB] = univ :=
    WP.Geometry.MetricDouble.whole_cover B
  have hgre (p : Space Γ C) : 0 ≤ d p := le_min zero_le_one infDist_nonneg
  have hle (p : Space Γ C) : d p ≤ 1 := min_le_left ..
  have hdis (p : Space Γ C) {b : Space Γ C} (hb : b ∈ B) :
      d p ≤ dist p b := (min_le_right ..).trans (infDist_le_dist_of_mem hb)
  have hRight (x : D[hB]) (hx : x ∉ range L[hB]) : x ∈ range R[hB] := by
    have hm : x ∈ range L[hB] ∪ range R[hB] := by rw [hcover]; trivial
    exact hm.resolve_left hx
  let f (x : D[hB]) := if h : x ∈ range L[hB] then d h.choose else -d (hRight x h).choose
  obtain ⟨hL, hR⟩ := finiteCut_double_isometries Δ F z hB
  have hLeft (p : Space Γ C) : f (L[hB] p) = d p := by
    have h : L[hB] p ∈ range L[hB] := mem_range_self p
    dsimp only [f]
    rw [dite_eq_left h, hL.injective h.choose_spec]
  have hRight' (p : Space Γ C) : f (R[hB] p) = -d p := by
    by_cases h : R[hB] p ∈ range L[hB]
    · dsimp only [f]
      rw [dite_eq_left h]
      have hb := (WP.Geometry.MetricDouble.left_eq_right_iff B
        (finiteCut_physicalBoundary_closed Δ F z) _ _).mp h.choose_spec
      have hd0 : d p = 0 := by
        dsimp only [d]
        rw [infDist_zero_of_mem (hb.1 ▸ hb.2), min_eq_right zero_le_one]
      rw [hb.1, hd0, neg_zero]
    · dsimp only [f]
      rw [dite_eq_right h, hR.injective (hRight (R[hB] p) h).choose_spec]
  have hs (x : D[hB]) : x ∈ range L[hB] ∪ range R[hB] := by rw [hcover]; trivial
  have hLip : LipschitzWith 1 d := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      (abs_min_sub_min_le_max (1:ℝ) (infDist p B) 1 (infDist q B)).trans
        (max_le (by simp) (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
          (lipschitz_infDist_pt (s := B)).dist_le_mul p q))
  have hCross (p q : Space Γ C) : dist (d p) (-d q) ≤ dist (L[hB] p) (R[hB] q) := by
    rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (add_nonneg (hgre p) (hgre q))]
    rw [show dist (L[hB] p) (R[hB] q) = ⨅ b : B, dist p b.val + dist q b.val from
      WP.Geometry.MetricDouble.cross_distance B p q]
    exact le_ciInf fun b => add_le_add (hdis p b.property) (hdis q b.property)
  refine ⟨f, ?_, hLeft, hRight', ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul]
    rcases hs x with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases hs y with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · simpa only [hLeft, hL.dist_eq, NNReal.coe_one, one_mul] using hLip.dist_le_mul p q
    · rw [hLeft,hRight']
      exact hCross p q
    · rw [hRight',hLeft,dist_comm (-d p) (d q),dist_comm (R[hB] p) (L[hB] q)]
      exact hCross q p
    · simpa only [hRight',dist_neg_neg,hR.dist_eq,NNReal.coe_one,one_mul] using hLip.dist_le_mul p q
  · have hSwap := WP.Geometry.MetricDouble.swapMap_sides B
    intro x
    rcases hs x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [show S[hB] (L[hB] p) = R[hB] p from hSwap.1 p,hLeft,hRight']
    · rw [show S[hB] (R[hB] p) = L[hB] p from hSwap.2 p,hRight',hLeft,neg_neg]
  · intro x
    rcases hs x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · simpa only [hLeft, abs_of_nonneg (hgre p)] using hle p
    · simpa only [hRight', abs_neg, abs_of_nonneg (hgre p)] using hle p

end WP.V5.Spectral.ShortPantsResidual
