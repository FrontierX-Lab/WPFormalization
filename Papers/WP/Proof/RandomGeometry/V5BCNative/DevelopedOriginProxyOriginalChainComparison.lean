import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyEq70
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyChainLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyOrdinaryCRTAlmostSure

/-! The ordinary common finite limit yields (70), (71), and the
rooted part of Proposition 43 on the same code and proxy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set Filter
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling WP.V5.Brownian.TangentCoding

private theorem original_actual_ordinary_proxy_limit_pseudometric
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop) (D : C(I×I,ℝ))
    (hProxy : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (tree n).val.1.numLeaves (tree n) s t-D (s,t)| < ε) :
    (∀ s t : I, 0 ≤ D (s,t)) ∧ (∀ s : I, D (s,s) = 0) ∧
    (∀ s t : I, D (s,t) = D (t,s)) ∧ (∀ s t u : I, D (s,u) ≤ D (s,t)+D (t,u)) := by
  let d : C(I×I,ℝ) := D.comp ⟨fun z : I×I => (unitInterval.symm z.1,unitInterval.symm z.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp continuous_snd)⟩
  have hd (s t : I) : d (unitInterval.symm s,unitInterval.symm t) = D (s,t) := by
    change D (unitInterval.symm (unitInterval.symm s),unitInterval.symm (unitInterval.symm t)) = D (s,t)
    rw [unitInterval.symm_symm,unitInterval.symm_symm]
  have hR : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (tree n).val.1.numLeaves (tree n)
          (unitInterval.symm s) (unitInterval.symm t)-d (s,t)| < ε := by
    intro ε hε
    filter_upwards [hProxy ε hε] with n hn
    exact fun s t => hn (unitInterval.symm s) (unitInterval.symm t)
  obtain ⟨h₀,hSelf,hSymm,hTri⟩ := original_actual_proxy_limit_pseudometric F tree hSize d hR
  exact ⟨fun s t => by simpa only [hd] using h₀ (unitInterval.symm s) (unitInterval.symm t),
    fun s => by simpa only [hd] using hSelf (unitInterval.symm s),
    fun s t => by simpa only [hd] using hSymm (unitInterval.symm s) (unitInterval.symm t),
    fun s t u => by simpa only [hd] using hTri (unitInterval.symm s) (unitInterval.symm t) (unitInterval.symm u)⟩

/-- The limit of the genuine ordinary horocycle proxies is bounded by
the chain metric of its common limiting excursion and labels. The
rooted equality holds at every global label minimum of this same code. -/
theorem original_ordinary_proxy_chain_comparison_of_joint_limit
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (E Z : C(ℝ,ℝ)) (D : C(I×I,ℝ))
    (hCRT : ∀ s t : I, E s = E t →
      (∀ x ∈ Icc (min s t) (max s t), E s ≤ E x) → D (s,t) = 0)
    (hLabels : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε)
    (hProxy : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (tree n).val.1.numLeaves (tree n) s t-D (s,t)| < ε) :
    (∀ s t : I, D (s,t) ≤ (1/2:ℝ)*(chainEDistance
      (finiteTreeSame 1 E) (finiteCost 1 Z) s t).toReal) ∧
    (∀ m : I, (∀ u ∈ Icc (0:ℝ) 1, Z m ≤ Z u) → ∀ s : I,
      D (m,s) = (Z s-Z m)/2 ∧
        (1/2:ℝ)*(chainEDistance (finiteTreeSame 1 E) (finiteCost 1 Z) m s).toReal = (Z s-Z m)/2) := by
  obtain ⟨h₀,hSelf,hSymm,hTri⟩ := original_actual_ordinary_proxy_limit_pseudometric F tree hSize D hProxy
  have hEq70 := original_proxy_eq70_bounds_of_joint_limit F tree hSize hGood Z D hLabels hProxy
  have hLower (s t : I) : (1/2:ℝ)*|Z s-Z t| ≤ D (s,t) := by
    rw [one_div,mul_comm]
    exact (hEq70 s t).1
  have hUpper (s t : I) : D (s,t) ≤ (1/2:ℝ)*circleLabelCost 1 Z s t := by
    rw [one_div,mul_comm]
    exact (hEq70 s t).2
  have hIdent (s t : I) (h : finiteTreeSame 1 E s t) : D (s,t) = 0 := by
    obtain ⟨he,hm⟩ := (finiteTreeSame_iff_endpoint_minimum 1 E E.continuous s t).mp h
    exact hCRT s t he (fun x hx => hm x ⟨hx.1,hx.2⟩)
  have hChain := original_proxy_le_scaled_finite_chainEDistance 1 (1/2) (by norm_num) E Z
    (fun s t => D (s,t)) h₀ hSelf hSymm hTri hIdent hUpper
  refine ⟨hChain,fun m hm s => ?_⟩
  obtain ⟨hRoot,hMetric⟩ := original_proxy_and_finite_chain_at_label_minimum 1 (1/2) (by norm_num) E Z
    Z.continuous (fun s t => D (s,t)) hLower hUpper hChain m s hm
  exact ⟨hRoot.trans (by ring),hMetric.trans (by ring)⟩

end WP.V5.Brownian.BC
