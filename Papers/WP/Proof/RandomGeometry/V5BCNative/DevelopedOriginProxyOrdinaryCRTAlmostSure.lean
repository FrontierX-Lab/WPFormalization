import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyCRTAlmostSure

/-! Read the CRT identification in the ordinary original DFS clock
used by the joint convergence (68). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling

private def reverseContourPairClock (D : C(I×I,ℝ)) : C(I×I,ℝ) :=
  D.comp ⟨fun z => (unitInterval.symm z.1,unitInterval.symm z.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp continuous_snd)⟩

private theorem reverse_contour_mem_interval {s t u : I}
    (hu : u ∈ Icc (min (unitInterval.symm s) (unitInterval.symm t))
      (max (unitInterval.symm s) (unitInterval.symm t))) :
    unitInterval.symm u ∈ Icc (min s t) (max s t) := by
  rcases le_total s t with h | h
  · have hRev := unitInterval.symm_le_symm.mpr h
    rw [min_eq_right hRev,max_eq_left hRev] at hu
    rw [min_eq_left h,max_eq_right h]
    exact ⟨unitInterval.le_symm_comm.mp hu.2,unitInterval.symm_le_comm.mp hu.1⟩
  · have hRev := unitInterval.symm_le_symm.mpr h
    rw [min_eq_left hRev,max_eq_right hRev] at hu
    rw [min_eq_right h,max_eq_left h]
    exact ⟨unitInterval.le_symm_comm.mp hu.2,unitInterval.symm_le_comm.mp hu.1⟩

private theorem reverse_contour_interior {u : I} (hu : u ∈ Ioo (0:I) 1) :
    unitInterval.symm u ∈ Ioo (0:I) 1 := by
  refine ⟨?_,?_⟩
  · simpa only [unitInterval.symm_one] using unitInterval.strictAnti_symm hu.2
  · simpa only [unitInterval.symm_zero] using unitInterval.strictAnti_symm hu.1

private theorem reverse_contour_local_min {profile : C(I,ℝ)} {u : I}
    (hu : IsLocalMin (reverseContourClock profile) u) : IsLocalMin profile (unitInterval.symm u) := by
  have hAt : IsLocalMin (reverseContourClock profile) (unitInterval.symm (unitInterval.symm u)) := by
    rwa [unitInterval.symm_symm]
  have hh := hAt.comp_continuous (unitInterval.continuous_symm.continuousAt
    (x:=unitInterval.symm u))
  have hFun : (⇑(reverseContourClock profile)) ∘ unitInterval.symm = profile := by
    funext x
    change profile (unitInterval.symm (unitInterval.symm x)) = profile x
    rw [unitInterval.symm_symm]
  rwa [hFun] at hh

/-- BC Proposition 42 on the exact ordinary contour height and the
ordinary finite leaf proxy of one coupled subsequence. -/
theorem ae_limiting_actual_ordinary_proxy_respects_excursion_identifications
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, 0 < size n → P.map (tree n) = strictFiniteBCTreeLaw (size n))
    (profile : Ω → C(I,ℝ)) (D : Ω → C(I×I,ℝ))
    (hProfile : ∀ᵐ w ∂P, profile w 0 = 0 ∧ profile w 1 = 0 ∧
      (∀ x ∈ Ioo (0:I) 1, 0 < profile w x) ∧
      (∀ a b : I, a ∈ Ioo (0:I) 1 → b ∈ Ioo (0:I) 1 →
        a ≠ b → IsLocalMin (profile w) a → IsLocalMin (profile w) b → profile w a ≠ profile w b))
    (hHeight : ∀ᵐ w ∂P,
      Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val) atTop (𝓝 (profile w)))
    (hProxy : ∀ᵐ w ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (size n) (tree n w) s t - D w (s,t)| < ε) :
    ∀ᵐ w ∂P, ∀ s t : I, profile w s = profile w t →
      (∀ x ∈ Icc (min s t) (max s t), profile w s ≤ profile w x) → D w (s,t) = 0 := by
  let p w := reverseContourClock (profile w)
  let d w := reverseContourPairClock (D w)
  have hP : ∀ᵐ w ∂P, p w 0 = 0 ∧ p w 1 = 0 ∧
      (∀ x ∈ Ioo (0:I) 1, 0 < p w x) ∧
      (∀ a b : I, a ∈ Ioo (0:I) 1 → b ∈ Ioo (0:I) 1 →
        a ≠ b → IsLocalMin (p w) a → IsLocalMin (p w) b → p w a ≠ p w b) := by
    filter_upwards [hProfile] with w hw
    refine ⟨?_,?_,fun x hx => hw.2.2.1 _ (reverse_contour_interior hx),?_⟩
    · change profile w (unitInterval.symm 0) = 0
      rw [unitInterval.symm_zero,hw.2.1]
    · change profile w (unitInterval.symm 1) = 0
      rw [unitInterval.symm_one,hw.1]
    · intro a b ha hb hab haMin hbMin
      exact hw.2.2.2 _ _ (reverse_contour_interior ha) (reverse_contour_interior hb)
        (fun h => hab (unitInterval.symm_inj.mp h))
        (reverse_contour_local_min haMin) (reverse_contour_local_min hbMin)
  have hH : ∀ᵐ w ∂P, Tendsto
      (fun n => reverseContourClock (finiteNormalizedContourHeight (tree n w).val)) atTop (𝓝 (p w)) := by
    filter_upwards [hHeight] with w hw
    exact tendsto_original_normalized_height_reverse (fun n => (tree n w).val) (profile w) hw
  have hD : ∀ᵐ w ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ)) * actualFiniteContourProxyDistance F (size n) (tree n w)
        (unitInterval.symm s) (unitInterval.symm t) - d w (s,t)| < ε := by
    filter_upwards [hProxy] with w hw
    intro ε hε
    filter_upwards [hw ε hε] with n hn
    exact fun s t => hn (unitInterval.symm s) (unitInterval.symm t)
  filter_upwards [ae_limiting_actual_proxy_respects_excursion_identifications P size hSizes F tree
    hTree hLaw p d hP hH hD] with w hw
  intro s t hEq hMin
  have hRev : p w (unitInterval.symm s) = p w (unitInterval.symm t) := by
    change profile w (unitInterval.symm (unitInterval.symm s)) =
      profile w (unitInterval.symm (unitInterval.symm t))
    simpa only [unitInterval.symm_symm] using hEq
  have hRevMin (u : I) (hu : u ∈ Icc (min (unitInterval.symm s) (unitInterval.symm t))
      (max (unitInterval.symm s) (unitInterval.symm t))) :
      p w (unitInterval.symm s) ≤ p w u := by
    change profile w (unitInterval.symm (unitInterval.symm s)) ≤ profile w (unitInterval.symm u)
    simpa only [unitInterval.symm_symm] using hMin _ (reverse_contour_mem_interval hu)
  have h := hw _ _ hRev hRevMin
  change D w (unitInterval.symm (unitInterval.symm s),unitInterval.symm (unitInterval.symm t)) = 0 at h
  simpa only [unitInterval.symm_symm] using h

end WP.V5.Brownian.BC
