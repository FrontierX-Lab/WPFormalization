import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVertexDepth

/-! Choose the incoming and outgoing visits of one actual common
ancestor by the last and first crossings of its integer depth. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP.V5.Brownian.BC

open Common

private theorem finite_origin_indexed_depth_adjacent_bound (t : StrictFiniteTree 0)
    (k : ℕ) (hk : k < (finiteContourOppositeVisits t.val).length) :
    finiteOriginIndexedSpineDepth t (k+1) ≤ finiteOriginIndexedSpineDepth t k+1 ∧
      finiteOriginIndexedSpineDepth t k ≤ finiteOriginIndexedSpineDepth t (k+1)+1 := by
  obtain ⟨h₀,h₁⟩ := finiteOriginIndexedSpineDepth_step t k hk
  rw [h₀,h₁]
  cases (finiteOppositeVisitAt t.val k).2 <;> simp <;> omega

/-- Two intervals bracketing the same superlevel component of the
actual contour give exact visits of one original vertex. -/
theorem finiteOrigin_exists_same_vertex_between_depth_crossings
    (t : StrictFiniteTree 0) (a p q b d : ℕ)
    (ha : a ≤ p) (hp : p ≤ q) (hq : q ≤ b) (hb : b ≤ (finiteContourOppositeVisits t.val).length)
    (hBelowA : finiteOriginIndexedSpineDepth t a < d)
    (hBelowB : finiteOriginIndexedSpineDepth t b < d)
    (hAbove : ∀ k, p ≤ k → k ≤ q → d ≤ finiteOriginIndexedSpineDepth t k) :
    ∃ i j : ℕ, a < i ∧ i ≤ p ∧ q ≤ j ∧ j < b ∧
      finiteOriginIndexedSpineDepth t i = d ∧ finiteOriginIndexedSpineDepth t j = d ∧
      finiteOriginIndexedSpineVertex t i = finiteOriginIndexedSpineVertex t j := by
  let H := finiteOriginIndexedSpineDepth t
  let L := (Finset.Icc a p).filter (fun k => H k < d)
  let R := (Finset.Icc q b).filter (fun k => H k < d)
  have hL : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,ha⟩,hBelowA⟩⟩
  have hR : R.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq,le_rfl⟩,hBelowB⟩⟩
  let l := L.max' hL
  let r := R.min' hR
  obtain ⟨hl,hLd⟩ := Finset.mem_filter.mp (Finset.max'_mem L hL)
  obtain ⟨hr,hRd⟩ := Finset.mem_filter.mp (Finset.min'_mem R hR)
  obtain ⟨haL,hLp⟩ := Finset.mem_Icc.mp hl
  obtain ⟨hqR,hRb⟩ := Finset.mem_Icc.mp hr
  have hlp : l < p := lt_of_le_of_ne hLp fun h => hLd.not_ge (by
    change d ≤ H l
    rw [h]
    exact hAbove p le_rfl hp)
  have hqr : q < r := lt_of_le_of_ne hqR fun h => hRd.not_ge (by
    change d ≤ H r
    rw [← h]
    exact hAbove q hp le_rfl)
  let i := l+1
  let j := r-1
  have hi : i ≤ p := hlp
  have hj : q ≤ j := Nat.le_sub_one_of_lt hqr
  have hr₀ : 0 < r := (Nat.zero_le _).trans_lt hqr
  have hJ : j+1 = r := Nat.sub_add_cancel (Nat.succ_le_of_lt hr₀)
  have hjr : j < r := by omega
  have hMid (k : ℕ) (hiK : i ≤ k) (hkJ : k ≤ j) : d ≤ H k := by
    by_contra! hNo
    by_cases hkp : k ≤ p
    · have hMem : k ∈ L := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨haL.trans (Nat.le_of_succ_le hiK),hkp⟩,hNo⟩
      exact (Nat.not_lt_of_ge (Finset.le_max' L k hMem)) hiK
    · by_cases hkq : k ≤ q
      · exact hNo.not_ge (hAbove k (le_of_lt (lt_of_not_ge hkp)) hkq)
      · have hMem : k ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_of_lt (lt_of_not_ge hkq),hkJ.trans (hjr.le.trans hRb)⟩,hNo⟩
        exact (Nat.not_lt_of_ge (Finset.min'_le R k hMem)) (hkJ.trans_lt hjr)
  have hStep₁ := (finite_origin_indexed_depth_adjacent_bound t l
    (hlp.trans_le (hp.trans (hq.trans hb)))).1
  have hStep₂ := (finite_origin_indexed_depth_adjacent_bound t j (hjr.trans_le (hRb.trans hb))).2
  change H i ≤ H l+1 at hStep₁
  change H j ≤ H (j+1)+1 at hStep₂
  rw [hJ] at hStep₂
  have hij : i ≤ j := hi.trans (hp.trans hj)
  have hiEq : H i = d := le_antisymm (hStep₁.trans (Nat.succ_le_of_lt hLd)) (hMid i le_rfl hij)
  have hjEq : H j = d := le_antisymm (hStep₂.trans (Nat.succ_le_of_lt hRd)) (hMid j hij le_rfl)
  refine ⟨i,j,haL.trans_lt (Nat.lt_succ_self _),hi,hj,hjr.trans_le hRb,hiEq,hjEq,?_⟩
  exact finiteOriginIndexedSpineVertex_eq_of_depth_minimum t i j d hij (hjr.le.trans (hRb.trans hb)) hiEq hjEq hMid

end WP.V5.Brownian.BC
