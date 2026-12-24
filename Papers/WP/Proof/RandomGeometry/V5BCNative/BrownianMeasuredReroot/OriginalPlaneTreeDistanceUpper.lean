import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceZero
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeJointLimit

/-! Every subsequential uniform limit of the rescaled contour distances on
the genuine trees is bounded above by the original Brownian sphere quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open OddBridge

variable {m : ℕ → ℕ} {hm : ∀ n, 0 < m n} {q : ∀ n, PlaneLabelledTree (m n)}
  {x : C(I, ℝ)} {d : C(I × I, ℝ)} {e z : C(ℝ, ℝ)}

local notation "J" =>
  fun n (p : I × I) => slotDistance (hm n) (q n) (Prod.fst p) (Prod.snd p)

private theorem ordered_tree (htop : Tendsto m atTop atTop)
    (hx : Tendsto (fun n => centeredShapePath (q n).1) atTop (𝓝 x))
    (h : TendstoUniformly (J) d atTop) (hi : InnerUnique x) (s t : I) (hst : s ≤ t)
    (he : x s = x t) (hmin : ∀ w ∈ Icc s t, x s ≤ x w) : d (s, t) = 0 := by
  rcases hst.eq_or_lt with rfl | hst'
  · exact limit_self h s
  by_cases hm' : ∃ u ∈ Ioo s t, x s = x u
  · obtain ⟨u, hu, hue⟩ := hm'
    have h₁ : d (s, u) = 0 := by
      refine limit_strict_tree htop hx h hu.1 ?_
      intro w hw
      rw [← hue, max_self]
      refine lt_of_le_of_ne (hmin w ⟨hw.1.le, (hw.2.trans hu.2).le⟩) ?_
      intro hh
      exact hi s w u t hw.1 hw.2 hu.2 (hh.symm.trans hue)
        (fun a ha => hh ▸ hmin a (Ioo_subset_Icc_self ha))
    have h₂ : d (u, t) = 0 := by
      refine limit_strict_tree htop hx h hu.2 ?_
      intro w hw
      rw [← hue, ← he, max_self]
      refine lt_of_le_of_ne (hmin w ⟨(hu.1.trans hw.1).le, hw.2.le⟩) ?_
      intro hh
      exact hi s u w t hu.1 hw.1 hw.2 (hue.symm.trans hh)
        (fun a ha => hue ▸ hmin a (Ioo_subset_Icc_self ha))
    exact le_antisymm ((limit_triangle h s u t).trans_eq (by rw [h₁, h₂, zero_add]))
      (limit_nonneg h s t)
  refine limit_strict_tree htop hx h hst' ?_
  intro w hw
  rw [← he, max_self]
  exact lt_of_le_of_ne (hmin w (Ioo_subset_Icc_self hw)) (fun hh => hm' ⟨w, hw, hh⟩)

theorem limit_tree (htop : Tendsto m atTop atTop)
    (hx : Tendsto (fun n => centeredShapePath (q n).1) atTop
      (𝓝 (originalNormalizedRadialUnitPath e)))
    (h : TendstoUniformly (J) d atTop) (hi : InnerUnique (originalNormalizedRadialUnitPath e))
    (s t : I) (ht : finiteTreeSame 1 e s t) : d (s, t) = 0 := by
  let y := originalNormalizedRadialUnitPath e
  obtain ⟨u, _, he, hu⟩ := segmentMin_min s t y
  have h₁ := hu s left_mem_uIcc
  have h₂ := hu t right_mem_uIcc
  have ht' : y s + y t - 2 * segmentMin s t y = 0 := by
    rw [segmentMin_original]
    exact ht
  rw [he] at ht'
  have hs : y s = y u := by linarith
  have ht'' : y t = y u := by linarith
  rcases le_total s t with hst | hts
  · apply ordered_tree htop hx h hi s t hst (hs.trans ht''.symm)
    exact fun w hw => hs.trans_le (hu w (Icc_subset_uIcc hw))
  rw [limit_comm h]
  apply ordered_tree htop hx h hi t s hts (ht''.trans hs.symm)
  rw [uIcc_of_ge hts] at hu
  exact fun w hw => ht''.trans_le (hu w hw)

theorem limit_circle (htop : Tendsto m atTop atTop)
    (hz : Tendsto (fun n => planeLabelPath (hm n) (scale (m n)) (q n)) atTop
      (𝓝 (originalNormalizedRadialUnitPath z)))
    (h : TendstoUniformly (J) d atTop) (s t : I) :
    d (s, t) ≤ circleLabelCost 1 z s t := by
  have ha := markScale_tendsto.comp htop
  have h₁ := ((hz.dist (tendsto_const_nhds (x := originalNormalizedRadialUnitPath z))).add ha)
  have h₂ := ((tendsto_const_nhds (x := circleLabelCost 1 z s t)).add
    (h₁.const_mul 4)).add (ha.const_mul 2)
  rw [dist_self, zero_add, mul_zero, add_zero, mul_zero, add_zero] at h₂
  exact le_of_tendsto_of_tendsto' (h.tendsto_at (s, t)) h₂
    (fun n => slotDistance_le_circle (hm n) (q n) z s t)

/-- Both types of steps in the original contour chain infimum control
the same limiting metric. -/
theorem limit_le_quotient (htop : Tendsto m atTop atTop)
    (hx : Tendsto (fun n => centeredShapePath (q n).1) atTop
      (𝓝 (originalNormalizedRadialUnitPath e)))
    (hz : Tendsto (fun n => planeLabelPath (hm n) (scale (m n)) (q n)) atTop
      (𝓝 (originalNormalizedRadialUnitPath z)))
    (h : TendstoUniformly (J) d atTop) (hi : InnerUnique (originalNormalizedRadialUnitPath e))
    (s t : I) : d (s, t) ≤ dist (finiteCodeProjection 1 e z s)
      (finiteCodeProjection 1 e z t) := by
  let D : PseudoEMetricSpace I := {
    edist := fun u v => ENNReal.ofReal (d (u, v))
    edist_self := fun u => by rw [limit_self h, ENNReal.ofReal_zero]
    edist_comm := fun u v => by rw [limit_comm h]
    edist_triangle := fun u v w => by
      rw [← ENNReal.ofReal_add (limit_nonneg h u v) (limit_nonneg h v w)]
      exact ENNReal.ofReal_le_ofReal (limit_triangle h u v w) }
  have H : ENNReal.ofReal (d (s, t)) ≤
      chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z) s t := by
    apply le_chainEDistance _ _ D _ _ s t
    · intro u v htree
      change ENNReal.ofReal (d (u, v)) = 0
      rw [limit_tree htop hx h hi u v htree, ENNReal.ofReal_zero]
    · exact fun u v => ENNReal.ofReal_le_ofReal (limit_circle htop hz h u v)
  have hf := (chainEDistance_le_labelCost (finiteTreeSame 1 e) (finiteCost 1 z) s t).trans_lt
    (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
  have hh := ENNReal.toReal_mono hf.ne H
  rw [ENNReal.toReal_ofReal (limit_nonneg h s t)] at hh
  exact hh

theorem ae_snake_innerUnique :
    ∀ᵐ p ∂normalizedFiniteSnakeLaw.toMeasure,
      InnerUnique (originalNormalizedRadialUnitPath p.1) := by
  have h : normalizedFiniteSnakeLaw.toMeasure.map Prod.fst =
      normalizedExcursionRadialBridgeLaw.toMeasure := by
    exact normalizedFiniteSnakeLaw_fst
  exact ae_of_ae_map measurable_fst.aemeasurable (p := fun e =>
    InnerUnique (originalNormalizedRadialUnitPath e)) (by rw [h]; exact ae_normalized_innerUnique)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
