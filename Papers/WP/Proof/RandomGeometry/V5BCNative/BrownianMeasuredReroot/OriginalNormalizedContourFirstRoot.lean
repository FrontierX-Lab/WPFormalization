import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourGridMetrics
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourPhases

/-! The whole tagged distance matrix of a finite original contour grid
has the same distribution after rooting at its first positive time. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- Express the same forward contour phase using a different intermediate
origin. -/
theorem relativeContourTime_relative (o r t : I) :
    relativeContourTime (relativeContourTime o r) (relativeContourTime o t) =
      relativeContourTime r t := by
  apply Subtype.ext
  change Int.fract (Int.fract ((t : ℝ) - o) - Int.fract ((r : ℝ) - o)) =
    Int.fract ((t : ℝ) - r)
  rw [Int.fract_fract_sub_fract]
  congr 1
  ring

theorem relativeContourTime_inj {o s t : I} (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (h : relativeContourTime o s = relativeContourTime o t) : s = t := by
  have h' := congrArg (relativeContourTime (relativeContourTime o (0 : I))) h
  rw [relativeContourTime_relative, relativeContourTime_relative,
    relativeContourTime_zero hs, relativeContourTime_zero ht] at h'
  exact h'

theorem recodeUnitContourLifetime_mem_rooted (r : I) (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) :
    recodeUnitContourLifetime r e ∈ rootedUnitContourLifetimes := by
  have h := rerootedUnitContourLifetime_rooted e he.1 he.2.1 he.2.2 r
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · exact (recodeUnitContourLifetime_apply_mem r 0 e he).trans h.2.1
  · exact (recodeUnitContourLifetime_apply_mem r 1 e he).trans h.2.2.1
  · rw [show recodeUnitContourLifetime r e x = rerootedUnitContourLifetime r e x from
      recodeUnitContourLifetime_apply_mem r ⟨x, hx⟩ e he]
    exact h.2.2.2 x

private theorem shiftedGrid_time_castSucc (n : ℕ) (b : Fin (n + 2) → I)
    (hb : Monotone b) (i : Fin (n + 1)) :
    (rerootedNormalizedContourGridTimes n b hb i.castSucc : ℝ) = (b i.succ : ℝ) - b 0 := by
  rw [rerootedNormalizedContourGridTimes, Fin.snoc_castSucc]
  rfl

private theorem shiftedGrid_time_last (n : ℕ) (b : Fin (n + 2) → I) (hb : Monotone b) :
    (rerootedNormalizedContourGridTimes n b hb (Fin.last (n + 1)) : ℝ) = 1 - (b 0 : ℝ) := by
  rw [rerootedNormalizedContourGridTimes, Fin.snoc_last]
  rfl

private theorem shiftedGrid_strictMono (n : ℕ) (b : Fin (n + 2) → I) (hb : StrictMono b)
    (hLast : (b (Fin.last (n + 1)) : ℝ) < 1) :
    StrictMono (rerootedNormalizedContourGridTimes n b hb.monotone) := by
  let c := rerootedNormalizedContourGridTimes n b hb.monotone
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  change (c i.castSucc : ℝ) < (c i.succ : ℝ)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.succ_last, shiftedGrid_time_castSucc, shiftedGrid_time_last, Fin.succ_last]
    exact sub_lt_sub_right hLast _
  · have hCast : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    rw [hCast, shiftedGrid_time_castSucc, shiftedGrid_time_castSucc]
    have h : (b j.castSucc.succ : ℝ) < (b j.succ.succ : ℝ) :=
      hb (Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ)
    exact sub_lt_sub_right h _

private def shiftedGrid_rootedIndex (n : ℕ) : Fin (n + 3) → Fin (n + 3) :=
  Fin.cases (Fin.last (n + 2)) (fun i => Fin.cases 0 (fun j => j.castSucc.succ) i)

private theorem shiftedGrid_rootedTime (n : ℕ) (b : Fin (n + 2) → I) (hb : StrictMono b)
    (hFirst : 0 < (b 0 : ℝ)) (hLast : (b (Fin.last (n + 1)) : ℝ) < 1)
    (i : Fin (n + 3)) :
    rootedContourGridTimes n (rerootedNormalizedContourGridTimes n b hb.monotone)
        (shiftedGrid_rootedIndex n i) =
      relativeContourTime (b 0) (rootedContourGridTimes n b i) := by
  let c := rerootedNormalizedContourGridTimes n b hb.monotone
  have hBound (j : Fin (n + 2)) : (b j : ℝ) < 1 :=
    (show (b j : ℝ) ≤ (b (Fin.last (n + 1)) : ℝ) from hb.monotone (Fin.le_last _)).trans_lt hLast
  apply Subtype.ext
  refine Fin.cases ?_ (fun j => ?_) i
  · change (c (Fin.last (n + 1)) : ℝ) = (relativeContourTime (b 0) 0 : ℝ)
    rw [shiftedGrid_time_last, relativeContourTime_of_lt (show (0 : I) < b 0 from hFirst)]
    · norm_num
    · simpa using hBound 0
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (0 : ℝ) = (relativeContourTime (b 0) (b 0) : ℝ)
      rw [relativeContourTime_self]
      rfl
    · change (c k.castSucc : ℝ) = (relativeContourTime (b 0) (b k.succ) : ℝ)
      rw [shiftedGrid_time_castSucc,
        relativeContourTime_of_le (hb.monotone (Fin.zero_le k.succ))]
      exact (sub_le_self _ (b 0).property.1).trans_lt (hBound k.succ)

/-- Tree distances on a fixed set of labelled original contour times. -/
def contourDistanceMatrix {α : Type*} (t : α → I) (e : C(ℝ, ℝ)) : α → α → ℝ :=
  fun i j => intervalLabelCost e (t i : ℝ) (t j : ℝ)

theorem measurable_contourDistanceMatrix {α : Type*} (t : α → I) :
    Measurable (contourDistanceMatrix t) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  exact (continuous_intervalLabelCost.comp (show Continuous
    (fun e : C(ℝ, ℝ) => (e, ((t i : ℝ), (t j : ℝ)))) by fun_prop)).measurable

/-- Rooting at the first positive time preserves the law of the entire
original tree metric matrix on those tagged contour observations. -/
theorem normalizedExcursionRadialBridgeLaw_firstRoot_distances (n : ℕ)
    (b : Fin (n + 2) → I) (hb : StrictMono b)
    (hFirst : 0 < (b 0 : ℝ)) (hLast : (b (Fin.last (n + 1)) : ℝ) < 1)
    {α : Type*} (i : α → Fin (n + 3)) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (contourDistanceMatrix (rootedContourGridTimes n b ∘ i)) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map
        (contourDistanceMatrix (relativeContourTime (b 0) ∘ (rootedContourGridTimes n b ∘ i))) := by
  let c := rerootedNormalizedContourGridTimes n b hb.monotone
  let τ := rootedContourGridTimes n b ∘ i
  let shifted := relativeContourTime (b 0) ∘ τ
  let q := shiftedGrid_rootedIndex n ∘ i
  let H (p : ContourGridAnchorData n) (j k : α) := contourGridRootedDistances n p (q j) (q k)
  let K := H ∘ readNormalizedContourGrid n c
  let R := recodeUnitContourLifetime (b 0)
  let μ := normalizedExcursionRadialBridgeLaw.toMeasure
  have hc := (shiftedGrid_strictMono n b hb hLast).monotone
  have hH : Measurable H :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun k =>
      (measurable_pi_apply (q k)).comp ((measurable_pi_apply (q j)).comp
        (measurable_contourGridRootedDistances n))
  have hE : ∀ᵐ e ∂μ, e ∈ rootedUnitContourLifetimes := by
    filter_upwards [ae_endpoints_normalizedExcursionRadialBridgeLaw,
      ae_holder_normalizedExcursionRadialBridgeLaw] with e he hNon
    exact ⟨he.1, he.2, hNon.1⟩
  have hTime (j : α) : rootedContourGridTimes n c (q j) = shifted j :=
    shiftedGrid_rootedTime n b hb hFirst hLast (i j)
  have hBound (j : Fin (n + 3)) : (rootedContourGridTimes n b j : ℝ) < 1 := by
    refine Fin.cases (by norm_num [rootedContourGridTimes]) (fun k => ?_) j
    change (b k : ℝ) < 1
    exact (show (b k : ℝ) ≤ (b (Fin.last (n + 1)) : ℝ) from
      hb.monotone (Fin.le_last k)).trans_lt hLast
  have hRead (e : C(ℝ, ℝ)) (he : e ∈ rootedUnitContourLifetimes) :
      K e = contourDistanceMatrix shifted e := by
    funext j k
    change contourGridRootedDistances n (readNormalizedContourGrid n c e) (q j) (q k) =
      intervalLabelCost e (shifted j : ℝ) (shifted k : ℝ)
    rw [contourGridRootedDistances_read n c hc e he, hTime, hTime]
  have hRecoded : K ∘ R =ᵐ[μ] contourDistanceMatrix τ := by
    filter_upwards [hE] with e he
    change K (R e) = contourDistanceMatrix τ e
    rw [hRead (R e) (recodeUnitContourLifetime_mem_rooted (b 0) e he)]
    funext j k
    have h := intervalLabelCost_recode_relativeContourTime e he 0 (b 0) (τ j) (τ k)
    have hj : (τ j : ℝ) < 1 := hBound (i j)
    have hk : (τ k : ℝ) < 1 := hBound (i k)
    rw [relativeContourTime_zero hj, relativeContourTime_zero hk,
      relativeContourTime_zero ((show (b 0 : ℝ) ≤ (b (Fin.last (n + 1)) : ℝ) from
        hb.monotone (Fin.zero_le _)).trans_lt hLast)] at h
    exact h
  change μ.map (contourDistanceMatrix τ) = μ.map (contourDistanceMatrix shifted)
  rw [← Measure.map_congr hRecoded]
  have hGrid := normalizedExcursionRadialBridgeLaw_recode_finiteGrid_law n b hb hFirst hLast
  have hLaw := congrArg (Measure.map H) hGrid
  have hMeas := measurable_readNormalizedContourGrid n c
  rw [Measure.map_map hH (hMeas.comp (measurable_recodeUnitContourLifetime (b 0))),
    Measure.map_map hH hMeas] at hLaw
  exact hLaw.trans (Measure.map_congr (hE.mono hRead))

end WP.V5.Brownian.MeasuredReroot
