import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts

/-! The actual two-sided lifetime tree relation at nonnegative continuous
lifetimes. The unbounded exterior intervals can be tested by lower bounds at
all times, retaining the original equality on the two endpoints. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace WP.V5.Brownian.TangentCoding

abbrev NonnegativeLifetimePath := {X : C(ℝ,ℝ) // ∀ t, 0 ≤ X t}

theorem continuous_intervalLabelCost :
    Continuous (fun p : C(ℝ,ℝ) × (ℝ × ℝ) => intervalLabelCost p.1 p.2.1 p.2.2) := by
  change Continuous (fun p : C(ℝ,ℝ) × (ℝ × ℝ) =>
    p.1 p.2.1 + p.1 p.2.2 - 2 * finiteLifetimeCovariance p.1 p.2.1 p.2.2)
  exact ((show Continuous (fun p : C(ℝ,ℝ) × (ℝ × ℝ) => p.1 p.2.1) by fun_prop).add
      (show Continuous (fun p : C(ℝ,ℝ) × (ℝ × ℝ) => p.1 p.2.2) by fun_prop)).sub
    (continuous_const.mul continuous_finiteLifetimeCovariance)

private theorem plane_endpoint_mem (s t : ℝ) :
    s ∈ planeLifetimeInterval s t ∧ t ∈ planeLifetimeInterval s t := by
  unfold planeLifetimeInterval
  split
  · exact ⟨left_mem_uIcc,right_mem_uIcc⟩
  · rcases le_total s t with hst | hts
    · rw [min_eq_left hst,max_eq_right hst]
      exact ⟨Or.inl (Set.self_mem_Iic),Or.inr (Set.self_mem_Ici)⟩
    · rw [min_eq_right hts,max_eq_left hts]
      exact ⟨Or.inr (Set.self_mem_Ici),Or.inl (Set.self_mem_Iic)⟩

theorem planeTreeSame_iff_lowerBound (X : NonnegativeLifetimePath) (s t : ℝ) :
    planeTreeSame X.val s t ↔ X.val s = X.val t ∧ ∀ u ∈ planeLifetimeInterval s t, X.val s ≤ X.val u := by
  obtain ⟨hs,ht⟩ := plane_endpoint_mem s t
  let K := X.val '' planeLifetimeInterval s t
  have hK : K.Nonempty := ⟨X.val s,s,hs,rfl⟩
  have hb : BddBelow K := ⟨0,fun x ⟨u,_,hx⟩ => hx ▸ X.property u⟩
  have hS : sInf K ≤ X.val s := csInf_le hb ⟨s,hs,rfl⟩
  have hT : sInf K ≤ X.val t := csInf_le hb ⟨t,ht,rfl⟩
  change X.val s + X.val t - 2 * sInf K = 0 ↔ _
  constructor
  · intro h
    have he : X.val s = sInf K := by linarith only [hS,hT,h]
    refine ⟨by linarith only [he,h],fun u hu => ?_⟩
    rw [he]
    exact csInf_le hb ⟨u,hu,rfl⟩
  · rintro ⟨he,hLower⟩
    have hi : X.val s ≤ sInf K := by
      apply le_csInf hK
      rintro x ⟨u,hu,rfl⟩
      exact hLower u hu
    linarith only [he,hi,hS]

private abbrev MarkedLifetime := NonnegativeLifetimePath × (ℝ × ℝ)

private theorem continuous_lifetimeAt (t : ℝ) : Continuous (fun p : MarkedLifetime => p.1.val t) := by
  fun_prop

private theorem continuous_lifetimeLeft : Continuous (fun p : MarkedLifetime => p.1.val p.2.1) := by
  fun_prop

private theorem continuous_lifetimeRight : Continuous (fun p : MarkedLifetime => p.1.val p.2.2) := by
  fun_prop

private def sameSideTree : Set MarkedLifetime :=
  {p | 0 ≤ p.2.1 * p.2.2 ∧
    p.1.val p.2.1 + p.1.val p.2.2 = 2 * finiteLifetimeCovariance p.1.val p.2.1 p.2.2}

private theorem isClosed_sameSideTree : IsClosed sameSideTree := by
  have hCov : Continuous (fun p : MarkedLifetime => finiteLifetimeCovariance p.1.val p.2.1 p.2.2) :=
    continuous_finiteLifetimeCovariance.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact (isClosed_le continuous_const (continuous_snd.fst.mul continuous_snd.snd)).inter
    (isClosed_eq (continuous_lifetimeLeft.add continuous_lifetimeRight) (continuous_const.mul hCov))

private def oppositeSideTree (a : ℝ) : Set MarkedLifetime :=
  {p | p.2.1 * p.2.2 ≤ a ∧ p.1.val p.2.1 = p.1.val p.2.2 ∧
    (∀ u, u < min p.2.1 p.2.2 → p.1.val p.2.1 ≤ p.1.val u) ∧
    (∀ u, max p.2.1 p.2.2 < u → p.1.val p.2.1 ≤ p.1.val u)}

private theorem isClosed_oppositeSideTree (a : ℝ) : IsClosed (oppositeSideTree a) := by
  refine (isClosed_le (continuous_snd.fst.mul continuous_snd.snd) continuous_const).inter
    ((isClosed_eq continuous_lifetimeLeft continuous_lifetimeRight).inter
      (IsClosed.inter ?_ ?_))
  · change IsClosed {p : MarkedLifetime | ∀ u : ℝ, u < min p.2.1 p.2.2 → p.1.val p.2.1 ≤ p.1.val u}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    simp only [imp_iff_not_or,not_lt]
    exact (isClosed_le (continuous_snd.fst.min continuous_snd.snd) continuous_const).union
      (isClosed_le continuous_lifetimeLeft (continuous_lifetimeAt u))
  · change IsClosed {p : MarkedLifetime | ∀ u : ℝ, max p.2.1 p.2.2 < u → p.1.val p.2.1 ≤ p.1.val u}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    simp only [imp_iff_not_or,not_lt]
    exact (isClosed_le continuous_const (continuous_snd.fst.max continuous_snd.snd)).union
      (isClosed_le continuous_lifetimeLeft (continuous_lifetimeAt u))

/-- The true crossing-zero lifetime identifications and same-sign
identifications together are a countable union of closed sets in the jointly
marked nonnegative lifetime carrier. -/
theorem planeTreeSame_eq_union_closed :
    ∃ F : ℕ → Set MarkedLifetime, (∀ n, IsClosed (F n)) ∧
      {p | planeTreeSame p.1.val p.2.1 p.2.2} = ⋃ n, F n := by
  let F : ℕ → Set MarkedLifetime := fun n => sameSideTree ∪ oppositeSideTree (-(1 / (n+1 : ℝ)))
  refine ⟨F,fun n => isClosed_sameSideTree.union (isClosed_oppositeSideTree _),?_⟩
  ext p
  obtain ⟨X,s,t⟩ := p
  change planeTreeSame X.val s t ↔ _
  simp only [F, Set.mem_iUnion, Set.mem_union]
  by_cases hSide : 0 ≤ s*t
  · have hOne : (X,s,t) ∈ sameSideTree ↔ planeTreeSame X.val s t := by
      change (0 ≤ s * t ∧ _) ↔ _
      simp only [hSide,true_and, planeTreeSame,planeLifetimeCovariance,planeLifetimeInterval,ite_eq_left,sub_eq_zero]
      rfl
    refine ⟨fun h => ⟨0,Or.inl (hOne.mpr h)⟩,?_⟩
    rintro ⟨n,h | h⟩
    · exact hOne.mp h
    · have hBad := h.1
      have hx : -(1 / ((n : ℝ) + 1)) < 0 := neg_lt_zero.mpr (by positivity)
      exact (not_lt_of_ge hSide (hBad.trans_lt hx)).elim
  · have hst : 0 < -(s*t) := by linarith only [lt_of_not_ge hSide]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hst
      obtain ⟨he,hLow⟩ := (planeTreeSame_iff_lowerBound X s t).mp h
      refine ⟨n,Or.inr ⟨by linarith only [hn],he,fun u hu => ?_,fun u hu => ?_⟩⟩
      · apply hLow u
        rw [planeLifetimeInterval,ite_eq_right hSide]
        exact mem_union_left _ hu.le
      · apply hLow u
        rw [planeLifetimeInterval,ite_eq_right hSide]
        exact mem_union_right _ hu.le
    · rintro ⟨n,h | h⟩
      · exact (hSide h.1).elim
      · obtain ⟨_,he,hL,hR⟩ := h
        apply (planeTreeSame_iff_lowerBound X s t).mpr
        refine ⟨he,?_⟩
        intro u hu
        rw [planeLifetimeInterval,ite_eq_right hSide] at hu
        rcases hu with h | h
        · rcases (show u ≤ min s t from h).lt_or_eq with h | rfl
          · exact hL u h
          · rcases le_total s t with hst | hts
            · rw [min_eq_left hst]
            · rw [min_eq_right hts,he]
        · rcases (show max s t ≤ u from h).lt_or_eq with h | rfl
          · exact hR u h
          · rcases le_total s t with hst | hts
            · rw [max_eq_right hst,he]
            · rw [max_eq_left hts]

end WP.V5.Brownian.TangentCoding
