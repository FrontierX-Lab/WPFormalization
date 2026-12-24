import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleHolomorphicCoordinate
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleNormalSide

/-! The holomorphic saddle chart has the actual oriented upper and lower sides. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Metric Set
open scoped Topology

private lemma eventually_saddleContourHolomorphic_off_of_im_ne_zero {a : ℝ} (ha : 0 < a)
    (q : ℝ) {ψ : ℂ → ℂ} (hL : (ψ ∘ saddleContourHolomorphic a) =ᶠ[𝓝 (q : ℂ)] id) :
    ∀ᶠ z in 𝓝 (q : ℂ), z.im ≠ 0 → saddleContourHolomorphic a z ∈ saddleOffContour a := by
  let φ := saddleContourHolomorphic a
  obtain ⟨r, hr, hB⟩ := eventually_nhds_iff_ball.mp hL
  let B := ball (q : ℂ) r
  let S : Set ℝ := (fun t : ℝ => (t : ℂ)) ⁻¹' Bᶜ
  have hS : IsClosed S := isOpen_ball.isClosed_compl.preimage continuous_ofReal
  have hImClosed := (saddleContour_isProperMap ha).isClosedMap S hS
  have hN : saddleContour a q ∉ saddleContour a '' S := by
    rintro ⟨t, ht, htq⟩
    have htq' := (saddleContour_injective ha) htq
    subst t
    exact ht (mem_ball_self hr)
  have hC := (saddleContourHolomorphic_analyticAt a q).continuousAt
  have hNear : ∀ᶠ z in 𝓝 (q : ℂ), φ z ∉ saddleContour a '' S := by
    change φ ⁻¹' (saddleContour a '' S)ᶜ ∈ 𝓝 (q : ℂ)
    apply hC.preimage_mem_nhds
    apply hImClosed.isOpen_compl.mem_nhds
    simpa only [saddleContourHolomorphic_real, mem_compl_iff] using hN
  filter_upwards [hNear, hL] with z hz hψ hi
  rintro ⟨t, ht⟩
  have hT : (t : ℂ) ∈ B := by
    by_contra h
    exact hz ⟨t, h, ht⟩
  have hEq : (t : ℂ) = z := by
    have hw := hB (t : ℂ) hT
    change ψ (saddleContourHolomorphic a (t : ℂ)) = (t : ℂ) at hw
    change ψ (saddleContourHolomorphic a z) = z at hψ
    rw [saddleContourHolomorphic_real a t, ht, hψ] at hw
    exact hw.symm
  exact hi (by rw [← hEq, ofReal_im])

private lemma saddleNormalPoint_hasDerivAt (a q : ℝ) :
    HasDerivAt (saddleNormalPoint a q) (I * saddleContourDeriv a q) 0 := by
  have hR : HasDerivAt (fun e : ℝ => (e : ℂ)) 1 (0 : ℝ) :=
    ofRealCLM.hasFDerivAt.hasDerivAt
  unfold saddleNormalPoint
  simpa only [one_mul] using
    ((hR.mul_const I).mul_const (saddleContourDeriv a q)).const_add (saddleContour a q)

private lemma saddleNormalPoint_zero' (a q : ℝ) :
    saddleNormalPoint a q 0 = saddleContour a q := by simp [saddleNormalPoint]

private lemma inverseSaddleNormalPoint_signs {a : ℝ} {q : ℝ} {ψ : ℂ → ℂ}
    (hψ : HasDerivAt ψ (saddleContourDeriv a q)⁻¹ (saddleContour a q))
    (hψ₀ : ψ (saddleContour a q) = (q : ℂ)) (hD : saddleContourDeriv a q ≠ 0) :
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < (ψ (saddleNormalPoint a q e)).im) ∧
    (∀ᶠ e in 𝓝[<] (0 : ℝ), (ψ (saddleNormalPoint a q e)).im < 0) := by
  let Z (e : ℝ) := ψ (saddleNormalPoint a q e)
  have hZ₀ : Z 0 = (q : ℂ) := by
    change ψ (saddleNormalPoint a q 0) = _
    rw [saddleNormalPoint_zero', hψ₀]
  have hZ : HasDerivAt Z I 0 := by
    have hh : HasDerivAt ψ (saddleContourDeriv a q)⁻¹ (saddleNormalPoint a q 0) := by
      rwa [saddleNormalPoint_zero']
    apply (hh.scomp 0 (saddleNormalPoint_hasDerivAt a q)).congr_deriv
    simp [smul_eq_mul, mul_assoc, mul_inv_cancel₀ hD]
  have hIm : HasDerivAt (fun e : ℝ => (Z e).im) 1 (0 : ℝ) := by
    have hd := imCLM.hasFDerivAt.comp_hasDerivAt 0 hZ
    change HasDerivAt (fun e : ℝ => (Z e).im) I.im (0 : ℝ) at hd
    simpa only [I_im] using hd
  have hs := hIm.tendsto_slope_zero.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
  have hGt : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono _ fun _ h => ne_of_gt h
  have hLt : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono _ fun _ h => ne_of_lt h
  have hZero : (Z 0).im = 0 := by rw [hZ₀, ofReal_im]
  constructor
  · filter_upwards [hs.filter_mono hGt, self_mem_nhdsWithin] with e he hE
    rw [zero_add, hZero, sub_zero, smul_eq_mul] at he
    exact pos_of_mul_pos_right he (inv_nonneg.mpr hE.le)
  · filter_upwards [hs.filter_mono hLt, self_mem_nhdsWithin] with e he hE
    rw [zero_add, hZero, sub_zero, smul_eq_mul] at he
    exact neg_of_mul_pos_right he (inv_nonpos.mpr hE.le)

/-- The upper and lower chart half-disks map to the same original oriented saddle sides. -/
theorem eventually_saddleContourHolomorphic_sides {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ∀ᶠ z in 𝓝 (q : ℂ),
      (0 < z.im → saddleContourHolomorphic a z ∈ saddlePlusSide a) ∧
      (z.im < 0 → saddleContourHolomorphic a z ∈ saddleMinusSide a) := by
  let φ := saddleContourHolomorphic a
  have hA : AnalyticAt ℂ φ (q : ℂ) := saddleContourHolomorphic_analyticAt a q
  have hD : saddleContourDeriv a q ≠ 0 := saddleContourDeriv_ne_zero ha q
  have hD' : deriv φ (q : ℂ) ≠ 0 := by simpa only [φ, deriv_saddleContourHolomorphic] using hD
  let ψ := hA.hasStrictDerivAt.localInverse φ _ (q : ℂ) hD'
  have hφq : φ (q : ℂ) = saddleContour a q := saddleContourHolomorphic_real a q
  have hL : (ψ ∘ φ) =ᶠ[𝓝 (q : ℂ)] id := hA.hasStrictDerivAt.eventually_left_inverse hD'
  have hR : (φ ∘ ψ) =ᶠ[𝓝 (saddleContour a q)] id := by
    rw [← hφq]
    exact hA.hasStrictDerivAt.eventually_right_inverse hD'
  have hψ₀ : ψ (saddleContour a q) = (q : ℂ) := by
    rw [← hφq]
    exact hL.eq_of_nhds
  have hψ : HasDerivAt ψ (saddleContourDeriv a q)⁻¹ (saddleContour a q) := by
    rw [← hφq, ← deriv_saddleContourHolomorphic, ← show saddleContourHolomorphic a = φ from rfl]
    exact (hA.hasStrictDerivAt.to_localInverse hD').hasDerivAt
  let Z (e : ℝ) := ψ (saddleNormalPoint a q e)
  have hNormal : Tendsto (saddleNormalPoint a q) (𝓝 (0 : ℝ)) (𝓝 (saddleContour a q)) := by
    simpa only [saddleNormalPoint_zero'] using
      (saddleNormalPoint_hasDerivAt a q).continuousAt.tendsto
  have hZT : Tendsto Z (𝓝 (0 : ℝ)) (𝓝 (q : ℂ)) := by
    simpa only [Function.comp_def, Z, hψ₀] using hψ.continuousAt.tendsto.comp hNormal
  have hn : ∀ᶠ e in 𝓝 (0 : ℝ), φ (Z e) = saddleNormalPoint a q e := hNormal.eventually hR
  obtain ⟨r, hr, hBall⟩ := eventually_nhds_iff_ball.mp
    ((eventually_saddleContourHolomorphic_off_of_im_ne_zero ha q hL).and hA.eventually_analyticAt)
  let U := ball (q : ℂ) r
  let Upos := U ∩ {z : ℂ | 0 < z.im}
  let Uneg := U ∩ {z : ℂ | z.im < 0}
  have hC : ContinuousOn φ U := fun z hz => (hBall z hz).2.continuousAt.continuousWithinAt
  have hCov : φ '' (U ∩ {z : ℂ | z.im ≠ 0}) ⊆ saddlePlusSide a ∪ saddleMinusSide a := by
    rintro z ⟨w, hw, rfl⟩
    rw [(saddleSides_partition ha).1]
    exact (hBall w hw.1).1 hw.2
  have hCpos : Convex ℝ Upos := (convex_ball _ _).inter
    (convex_halfSpace_gt imCLM.toLinearMap.isLinear 0)
  have hCneg : Convex ℝ Uneg := (convex_ball _ _).inter
    (convex_halfSpace_lt imCLM.toLinearMap.isLinear 0)
  have hPrePos := hCpos.isPreconnected.image φ (hC.mono inter_subset_left)
  have hPreNeg := hCneg.isPreconnected.image φ (hC.mono inter_subset_left)
  have hs := inverseSaddleNormalPoint_signs hψ hψ₀ hD
  have hNS := eventually_saddleNormalPoint_sides ha q
  have hZU : ∀ᶠ e in 𝓝 (0 : ℝ), Z e ∈ U := hZT.eventually (ball_mem_nhds _ hr)
  have hWpos : (φ '' Upos ∩ saddlePlusSide a).Nonempty := by
    have H : ∀ᶠ e in 𝓝[>] (0 : ℝ), Z e ∈ Upos ∧ φ (Z e) ∈ saddlePlusSide a := by
      filter_upwards [hs.1, hNS.1, hn.filter_mono nhdsWithin_le_nhds,
        hZU.filter_mono nhdsWithin_le_nhds] with e hi hSide he hU
      exact ⟨⟨hU, hi⟩, he.symm ▸ hSide⟩
    obtain ⟨e, hU, he⟩ := H.exists
    exact ⟨φ (Z e), ⟨Z e, hU, rfl⟩, he⟩
  have hWneg : (φ '' Uneg ∩ saddleMinusSide a).Nonempty := by
    have H : ∀ᶠ e in 𝓝[<] (0 : ℝ), Z e ∈ Uneg ∧ φ (Z e) ∈ saddleMinusSide a := by
      filter_upwards [hs.2, hNS.2, hn.filter_mono nhdsWithin_le_nhds,
        hZU.filter_mono nhdsWithin_le_nhds] with e hi hSide he hU
      exact ⟨⟨hU, hi⟩, he.symm ▸ hSide⟩
    obtain ⟨e, hU, he⟩ := H.exists
    exact ⟨φ (Z e), ⟨Z e, hU, rfl⟩, he⟩
  have hOpen := saddleSides_isOpen ha
  have hDis := (saddleSides_partition ha).2
  have hSP : Upos ⊆ U ∩ {z : ℂ | z.im ≠ 0} := fun _ hz => ⟨hz.1, ne_of_gt hz.2⟩
  have hSN : Uneg ⊆ U ∩ {z : ℂ | z.im ≠ 0} := fun _ hz => ⟨hz.1, ne_of_lt hz.2⟩
  have hPos := hPrePos.subset_left_of_subset_union hOpen.1 hOpen.2 hDis
    ((image_mono hSP).trans hCov) hWpos
  have hNeg := hPreNeg.subset_right_of_subset_union hOpen.1 hOpen.2 hDis
    ((image_mono hSN).trans hCov) hWneg
  filter_upwards [ball_mem_nhds (q : ℂ) hr] with z hz
  exact ⟨fun hi => hPos ⟨z, ⟨hz, hi⟩, rfl⟩, fun hi => hNeg ⟨z, ⟨hz, hi⟩, rfl⟩⟩

end WP.Analysis.PainleveKapaevSaddleActual
