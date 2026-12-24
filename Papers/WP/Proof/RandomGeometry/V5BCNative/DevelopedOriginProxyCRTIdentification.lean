import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourExcursionVertices
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyLimitPseudometric

/-! The pathwise implication in BC Proposition 42: any continuous
kernel limit of the actual finite proxies respects the simultaneous
excursion's equivalence relation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WP.V5.Brownian.BC.Geometry WPQStarClassCoupling

theorem finiteOriginIndexedSpineVertex_ends (t : StrictFiniteTree 0) :
    finiteOriginIndexedSpineVertex t 0 =
      finiteOriginIndexedSpineVertex t (finiteContourOppositeVisits t.val).length := by
  have h : finiteOppositeVisitAt t.val 0 = ([],true) := by
    unfold finiteOppositeVisitAt finiteContourOppositeVisits
    cases decode t.val.1 t.val.2 <;> simp [contourOppositeVisits]
  have hFirst : (finiteOriginIndexedSpineVertex t 0).val = none := by
    simp [finiteOriginIndexedSpineVertex,h,contourVisitStartTag,tagParent,contourCornerTag]
  have hLast : (finiteOriginIndexedSpineVertex t (finiteContourOppositeVisits t.val).length).val = none := by
    simp [finiteOriginIndexedSpineVertex,finiteOppositeVisitAt,contourVisitStartTag,tagParent,contourCornerTag]
  exact Subtype.ext (hFirst.trans hLast.symm)

theorem finiteOriginIndexedSpineTime_zero (t : StrictFiniteTree 0) :
    finiteOriginIndexedSpineTime t 0 (Nat.zero_le _) = 0 := by
  apply Subtype.ext
  simp [finiteOriginIndexedSpineTime]

theorem finiteOriginIndexedSpineTime_one (t : StrictFiniteTree 0) :
    finiteOriginIndexedSpineTime t (finiteContourOppositeVisits t.val).length le_rfl = 1 := by
  have hD : ((finiteContourOppositeVisits t.val).length:ℝ) ≠ 0 := by
    exact_mod_cast (finiteContourOppositeVisits_length_pos t.val).ne'
  apply Subtype.ext
  simp [finiteOriginIndexedSpineTime,hD]

/-- In the simultaneous continuous limit of the real normalized
heights and physical leaf proxies, the two times of every CRT
identification have limiting distance zero. The vanishing repeated
vertex bound is the pathwise consequence of the strict finite law. -/
theorem limiting_actual_proxy_zero_of_excursion_identification
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (profile : C(I,ℝ))
    (hHeight : Tendsto (fun n => reverseContourClock (finiteNormalizedContourHeight (tree n).val)) atTop (𝓝 profile))
    (hOrigin : profile 0 = 0) (hEnd : profile 1 = 0)
    (hPositive : ∀ x ∈ Ioo (0:I) 1, 0 < profile x)
    (hDistinct : ∀ a b : I, a ∈ Ioo (0:I) 1 → b ∈ Ioo (0:I) 1 →
      a ≠ b → IsLocalMin profile a → IsLocalMin profile b → profile a ≠ profile b)
    (D : C(I × I,ℝ))
    (hProxy : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (tree n).val.1.numLeaves (tree n)
          (unitInterval.symm s) (unitInterval.symm t) - D (s,t)| < ε)
    (hRepeated : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i j : ℕ,
      ∀ (hi : i ≤ (finiteContourOppositeVisits (tree n).val).length)
        (hj : j ≤ (finiteContourOppositeVisits (tree n).val).length),
      finiteOriginIndexedSpineVertex (tree n) i = finiteOriginIndexedSpineVertex (tree n) j →
      (((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (tree n).val.1.numLeaves (tree n)
          (unitInterval.symm (finiteOriginIndexedSpineTime (tree n) i hi))
          (unitInterval.symm (finiteOriginIndexedSpineTime (tree n) j hj)) ≤ ε)
    (s t : I) (hBoth : profile s = profile t)
    (hMin : ∀ x ∈ Icc (min s t) (max s t), profile s ≤ profile x) :
    D (s,t) = 0 := by
  obtain ⟨hNonneg,hSelf,hSymm,_⟩ := original_actual_proxy_limit_pseudometric F tree hSize D hProxy
  have hOrdered (s t : I) (hst : s < t) (hBoth : profile s = profile t)
      (hMin : ∀ x ∈ Icc s t, profile s ≤ profile x) : D (s,t) = 0 := by
    by_contra! hNe
    have hD : 0 < D (s,t) := lt_of_le_of_ne (hNonneg s t) hNe.symm
    let ε := D (s,t)/4
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hTop : t ≤ (1:I) := t.property.2
    have hBottom : (0:I) ≤ s := s.property.1
    have hS₁ : s < (1:I) := hst.trans_le hTop
    have hT₀ : (0:I) < t := hBottom.trans_lt hst
    by_cases hS₀ : s = 0
    · have hT₁ : t = (1:I) := by
        by_contra h
        have hh := hPositive t ⟨hT₀,lt_of_le_of_ne hTop h⟩
        rw [hS₀,hOrigin] at hBoth
        exact hh.ne' hBoth.symm
      subst s
      subst t
      have hEventually : ∀ᶠ n in (atTop : Filter ℕ), False := by
        filter_upwards [hProxy ε hε,hRepeated ε hε] with n hp hr
        have hRep := hr 0 (finiteContourOppositeVisits (tree n).val).length
          (Nat.zero_le _) le_rfl (finiteOriginIndexedSpineVertex_ends (tree n))
        rw [finiteOriginIndexedSpineTime_zero,finiteOriginIndexedSpineTime_one] at hRep
        have hLower := (abs_lt.mp (hp 0 1)).1
        dsimp only [ε] at hRep hLower
        linarith only [hD,hRep,hLower]
      obtain ⟨n,hn⟩ := eventually_atTop.1 hEventually
      exact hn n le_rfl
    · have hS₀' : (0:I) < s := lt_of_le_of_ne hBottom (Ne.symm hS₀)
      have hT₁ : t < (1:I) := by
        by_contra! h
        have hh := hPositive s ⟨hS₀',hS₁⟩
        rw [le_antisymm hTop h,hEnd] at hBoth
        exact hh.ne' hBoth
      obtain ⟨δ,hδ,hC⟩ := Metric.continuousAt_iff.mp D.continuous.continuousAt ε hε
      obtain ⟨x₀,x₁,hs,hx⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0,hS₀'⟩ ⟨1,hS₁⟩).mp
        (Metric.ball_mem_nhds s hδ)
      obtain ⟨y₀,y₁,ht,hy⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0,hT₀⟩ ⟨1,hT₁⟩).mp
        (Metric.ball_mem_nhds t hδ)
      have hEventually : ∀ᶠ n in (atTop : Filter ℕ), False := by
        filter_upwards [eventually_original_spine_same_vertex_of_excursion_identification
          tree hSize profile hHeight hDistinct s t x₀ x₁ y₀ y₁ hs ht hst hBoth hMin,
          hProxy ε hε,hRepeated ε hε] with n hn hp hr
        obtain ⟨i,j,hi,hj,hI,hJ,hSame⟩ := hn
        let u := finiteOriginIndexedSpineTime (tree n) i hi
        let v := finiteOriginIndexedSpineTime (tree n) j hj
        have hPair : dist (u,v) (s,t) < δ := by
          rw [Prod.dist_eq]
          exact max_lt (hx hI) (hy hJ)
        have hLower := (abs_lt.mp (hp u v)).1
        have hRep := hr i j hi hj hSame
        have hClose := hC hPair
        rw [Real.dist_eq] at hClose
        have hClose' := (abs_lt.mp hClose).1
        dsimp only [ε] at hRep hLower hClose'
        linarith only [hD,hRep,hLower,hClose']
      obtain ⟨n,hn⟩ := eventually_atTop.1 hEventually
      exact hn n le_rfl
  rcases lt_trichotomy s t with h | rfl | h
  · rw [min_eq_left h.le,max_eq_right h.le] at hMin
    exact hOrdered s t h hBoth hMin
  · exact hSelf s
  · rw [min_eq_right h.le,max_eq_left h.le] at hMin
    rw [hSymm]
    exact hOrdered t s h hBoth.symm (fun x hx => hBoth ▸ hMin x hx)

end WP.V5.Brownian.BC
