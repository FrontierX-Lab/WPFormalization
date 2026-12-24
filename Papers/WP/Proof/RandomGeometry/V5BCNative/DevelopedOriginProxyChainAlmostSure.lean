import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyOriginalChainComparison

/-! The ordinary strict finite source supplies the simultaneous
almost sure chain domination and rooted equality. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling WP.V5.Brownian.TangentCoding

/-- The common genuine finite height, label and proxy limits obey (71)
and the rooted part of Proposition 43 on one probability space. -/
theorem ae_original_ordinary_proxy_chain_comparison_of_joint_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, 0 < size n → P.map (tree n) = strictFiniteBCTreeLaw (size n))
    (E Z : Ω → C(ℝ,ℝ)) (D : Ω → C(I×I,ℝ))
    (hProfile : ∀ᵐ w ∂P, E w 0 = 0 ∧ E w 1 = 0 ∧
      (∀ x ∈ Ioo (0:I) 1, 0 < E w x) ∧
      (∀ a b : I, a ∈ Ioo (0:I) 1 → b ∈ Ioo (0:I) 1 →
        a ≠ b → IsLocalMin (fun u : I => E w u) a → IsLocalMin (fun u : I => E w u) b →
        E w a ≠ E w b))
    (hHeight : ∀ᵐ w ∂P,
      Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val) atTop
        (𝓝 ((E w).comp ⟨Subtype.val,continuous_subtype_val⟩)))
    (hLabels : ∀ᵐ w ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n w) s-Z w s| < ε)
    (hProxy : ∀ᵐ w ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (size n) (tree n w) s t-D w (s,t)| < ε) :
    ∀ᵐ w ∂P,
      (∀ s t : I, D w (s,t) ≤ (1/2:ℝ)*(chainEDistance
        (finiteTreeSame 1 (E w)) (finiteCost 1 (Z w)) s t).toReal) ∧
      (∀ m : I, (∀ u ∈ Icc (0:ℝ) 1, Z w m ≤ Z w u) → ∀ s : I,
        D w (m,s) = (Z w s-Z w m)/2 ∧ (1/2:ℝ)*(chainEDistance
          (finiteTreeSame 1 (E w)) (finiteCost 1 (Z w)) m s).toReal = (Z w s-Z w m)/2) := by
  let profile (w : Ω) : C(I,ℝ) := (E w).comp ⟨Subtype.val,continuous_subtype_val⟩
  have hCRT := ae_limiting_actual_ordinary_proxy_respects_excursion_identifications
    P size hSizes F tree hTree hLaw profile D hProfile hHeight hProxy
  obtain ⟨k,hk,hGood⟩ := exists_subseq_ae_original_finite_contour_path_good P size hSizes tree hTree hLaw
  filter_upwards [hCRT,hGood,hLabels,hProxy] with w hIdent hg hl hp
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
  have hLabelsK (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ s : I,
      |(((trees n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (trees n) s-
        Z w s| < ε := by
    filter_upwards [hkTop.eventually (hl ε hε),hSizeEq] with n hn hs
    intro s
    rw [←hs]
    exact hn s
  have hProxyK (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ s t : I,
      |(((trees n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (trees n).val.1.numLeaves (trees n) s t-D w (s,t)| < ε := by
    filter_upwards [hkTop.eventually (hp ε hε),hSizeEq] with n hn hs
    intro s t
    rw [←hs]
    exact hn s t
  exact original_ordinary_proxy_chain_comparison_of_joint_limit F trees hS hG
    (E w) (Z w) (D w) hIdent hLabelsK hProxyK

end WP.V5.Brownian.BC
