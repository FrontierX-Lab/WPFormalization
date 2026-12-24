import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyCRTIdentification
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyVertexAlmostSure

/-! CRT identification on a single joint finite coupling, along the
genuine strict WP finite laws of BC Proposition 42. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw

/-- A common uniform subsequential limit of the actual finite contour
height and the actual leaf proxy satisfies the CRT identifications a.s.
The further subsequence only makes their same finite bad events
summable and preserves both original uniform limits. -/
theorem ae_limiting_actual_proxy_respects_excursion_identifications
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
      Tendsto (fun n => reverseContourClock (finiteNormalizedContourHeight (tree n w).val)) atTop (𝓝 (profile w)))
    (hProxy : ∀ᵐ w ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (size n) (tree n w) (unitInterval.symm s) (unitInterval.symm t) -
        D w (s,t)| < ε) :
    ∀ᵐ w ∂P, ∀ s t : I, profile w s = profile w t →
      (∀ x ∈ Icc (min s t) (max s t), profile w s ≤ profile w x) → D w (s,t) = 0 := by
  obtain ⟨k,hk,hGood⟩ := exists_subseq_ae_original_finite_contour_path_good P size hSizes tree hTree hLaw
  filter_upwards [hGood,hProfile,hHeight,hProxy] with w hg hProf hh hp
  let trees (n : ℕ) := tree (k n) w
  have hkTop : Tendsto k atTop atTop := hk.tendsto_atTop
  have hSizeEq : (fun n => size (k n)) =ᶠ[atTop] (fun n => (trees n).val.1.numLeaves) := by
    filter_upwards [hg] with n hn
    exact hn.2.1.symm
  have hS : Tendsto (fun n => (trees n).val.1.numLeaves) atTop atTop :=
    (hSizes.comp hkTop).congr' hSizeEq
  have hG : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (trees n).val.1.numLeaves (trees n) := by
    filter_upwards [hg,hSizeEq] with n hn hs
    rw [←hs]
    exact hn
  have hProxyK (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ s t : I,
      |(((trees n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (trees n).val.1.numLeaves (trees n)
          (unitInterval.symm s) (unitInterval.symm t) - D w (s,t)| < ε := by
    filter_upwards [hkTop.eventually (hp ε hε),hSizeEq] with n hn hs
    intro s t
    rw [←hs]
    exact hn s t
  exact limiting_actual_proxy_zero_of_excursion_identification F trees hS (profile w) (hh.comp hkTop)
    hProf.1 hProf.2.1 hProf.2.2.1 hProf.2.2.2 (D w) hProxyK
    (actual_finite_proxy_same_vertex_eventually_of_path_good F trees hS hG)

end WP.V5.Brownian.BC
