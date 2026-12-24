import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyPublishedReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyExactScale
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyChainAlmostSure

/-! The measured minimum-root law is applied at the original BC label
scale on the same joint limit as the physical finite proxy. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal Topology UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw WP.V5.Brownian.TangentCoding

private theorem originalOrdinaryChainKernel_scaled
    (e z : C(ℝ, ℝ)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (s t : I) :
    originalOrdinaryChainKernel (a • e) (b • z) (s,t) =
      b * originalOrdinaryChainKernel e z (s,t) := by
  rw [originalOrdinaryChainKernel_vertical_scales e z a b ha hb,
    originalOrdinaryChainKernel_apply]
  ring

attribute [local irreducible] originalOrdinaryChainKernel

/-- The actual label scale and positive lifetime scale preserve
the classical minimum-root law on the original joint sample. -/
theorem actual_scaled_chain_minimum_reroot_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (code : Ω → C(ℝ, ℝ) × C(ℝ, ℝ)) (hCode : Measurable code)
    (hMarginal : P.map code = (normalizedFiniteSnakeLaw : Measure (C(ℝ, ℝ) × C(ℝ, ℝ))))
    (hPublished : PublishedBrownianMinimumDistanceLaw) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IdentDistrib
      (fun x : Ω × (I × I) =>
        originalOrdinaryChainKernel (a • (code x.1).1) (b • (code x.1).2) x.2)
      (fun x : Ω × (I × I) =>
        originalOrdinaryChainKernel (a • (code x.1).1) (b • (code x.1).2)
          (originalContourLabelFirstMinimum (code x.1).2, x.2.1))
      (P.prod volume) (P.prod volume) := by
  convert (actual_normalized_chain_minimum_reroot_law P code hCode hMarginal hPublished).comp
    (show Measurable (fun x : ℝ => b * x) from measurable_const.mul measurable_id) using 1
  · funext x
    exact originalOrdinaryChainKernel_scaled _ _ a b ha hb x.2.1 x.2.2
  · funext x
    exact originalOrdinaryChainKernel_scaled _ _ a b ha hb _ _

/-- Once the actual finite WP uniform-mark law is available, the
original common proxy limit is the canonical Brownian chain, with the
correct vertical scaling and root on the original joint sample. -/
theorem ae_actual_ordinary_proxy_eq_original_scaled_chain_of_joint_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, 0 < size n → P.map (tree n) = strictFiniteBCTreeLaw (size n))
    (code : Ω → C(ℝ, ℝ) × C(ℝ, ℝ)) (hCode : Measurable code)
    (hMarginal : P.map code = (normalizedFiniteSnakeLaw : Measure (C(ℝ, ℝ) × C(ℝ, ℝ))))
    (hPublished : PublishedBrownianMinimumDistanceLaw)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (D : Ω → C(I × I, ℝ))
    (hD : Measurable (fun x : Ω × (I × I) => D x.1 x.2))
    (hProfile : ∀ᵐ w ∂P, (a • (code w).1) 0 = 0 ∧ (a • (code w).1) 1 = 0 ∧
      (∀ x ∈ Ioo (0:I) 1, 0 < (a • (code w).1) x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun u : I => (a • (code w).1) u) i →
        IsLocalMin (fun u : I => (a • (code w).1) u) j →
        (a • (code w).1) i ≠ (a • (code w).1) j))
    (hHeight : ∀ᵐ w ∂P,
      Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val) atTop
        (𝓝 ((a • (code w).1).comp ⟨Subtype.val, continuous_subtype_val⟩)))
    (hLabels : ∀ᵐ w ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n w) s -
        (b • (code w).2) s| < ε)
    (hProxy : ∀ᵐ w ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (size n) (tree n w) s t-D w (s,t)| < ε)
    (hWPReroot : IdentDistrib (fun x : Ω × (I × I) => D x.1 x.2)
      (fun x : Ω × (I × I) => D x.1 (originalContourLabelFirstMinimum (code x.1).2, x.2.1))
      (P.prod volume) (P.prod volume)) :
    ∀ᵐ w ∂P, D w = originalOrdinaryChainKernel (a • (code w).1) (b • (code w).2) := by
  let E (w : Ω) : C(ℝ, ℝ) := a • (code w).1
  let Z (w : Ω) : C(ℝ, ℝ) := b • (code w).2
  let m (w : Ω) : I := originalContourLabelFirstMinimum (code w).2
  let B (w : Ω) : C(I × I, ℝ) := originalOrdinaryChainKernel (E w) (Z w)
  have hm : Measurable m := measurable_originalContourLabelFirstMinimum.comp hCode.snd
  have hEZ : Measurable (fun w => (E w,Z w)) := by
    change Measurable (fun w => (a • (code w).1,b • (code w).2))
    have hmul (c : ℝ) : Measurable (fun p : C(ℝ, ℝ) => c • p) :=
      (continuous_const_smul c : Continuous (fun p : C(ℝ, ℝ) => c • p)).measurable
    exact ((hmul a).comp hCode.fst).prodMk ((hmul b).comp hCode.snd)
  have hB : Measurable (fun x : Ω × (I × I) => B x.1 x.2) :=
    measurable_originalOrdinaryChainKernel_eval.comp (hEZ.prodMap measurable_id)
  have hNonneg : ∀ᵐ w ∂P, ∀ s t : I, 0 ≤ D w (s,t) := by
    filter_upwards [hProxy] with w hw
    intro s t
    by_contra! h
    obtain ⟨n,hn⟩ := (hw (-D w (s,t)) (neg_pos.mpr h)).exists
    have hsc : 0 ≤ ((size n:ℝ)+1)^(-(1/4:ℝ)) := Real.rpow_nonneg (by positivity) _
    have hDist : 0 ≤ actualFiniteContourProxyDistance F (size n) (tree n w) s t := by
      let q := tree n w
      let _ : DiscreteTopology (finiteStrictLift F q).group :=
        WP.V5.Stage1.CoherentLift.classicalLift_discrete _ (finiteCofiniteGroup F q).val.property.2
      let _ : IsCancelSMul (finiteStrictLift F q).group ℍ :=
        WP.V5.Stage1.CoherentLift.classicalLift_free _ (finiteCofiniteGroup F q).val.property.2
      apply Real.sInf_nonneg
      rintro _ ⟨_, _, _, _, rfl⟩
      exact dist_nonneg
    linarith only [(abs_lt.mp (hn s t)).2,mul_nonneg hsc hDist]
  have hComp := ae_original_ordinary_proxy_chain_comparison_of_joint_limit P size hSizes
    F tree hTree hLaw E Z D hProfile hHeight hLabels hProxy
  have hDom : ∀ᵐ w ∂P, ∀ s t : I, D w (s,t) ≤ B w (s,t) := by
    filter_upwards [hComp] with w hw
    intro s t
    exact (hw.1 s t).trans_eq (originalOrdinaryChainKernel_apply (E w) (Z w) s t).symm
  have hRoot : ∀ᵐ w ∂P, ∀ s : I, D w (m w,s) = B w (m w,s) := by
    filter_upwards [hComp] with w hw
    have hMin (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : Z w (m w) ≤ Z w u := by
      change b * (code w).2 (m w) ≤ b * (code w).2 u
      exact mul_le_mul_of_nonneg_left (originalContourLabelFirstMinimum_min (code w).2 u hu) hb.le
    intro s
    obtain ⟨h₁,h₂⟩ := hw.2 (m w) hMin s
    exact h₁.trans (h₂.symm.trans (originalOrdinaryChainKernel_apply (E w) (Z w) (m w) s).symm)
  exact ae_original_ordinary_proxy_eq_chain_of_reroot_laws P D B m hm hD hB hNonneg hDom hRoot
    hWPReroot (actual_scaled_chain_minimum_reroot_law P code hCode hMarginal hPublished a b ha hb)

end WP.V5.Brownian.BC
