import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenArcSpeed
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.Jacobian

/-! The exact one-dimensional physical Hausdorff measure on an embedded
regular arc, including arbitrary Borel portions of the arc. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal NNReal Function

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel

private theorem measure_le_hausdorff_image_of_lower_dist
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : ℝ → Y) (S : Set ℝ) (k : ℝ≥0) (hk : k ≠ 0)
    (h : ∀ x ∈ S, ∀ y ∈ S, (k : ℝ) * dist x y ≤ dist (f x) (f y)) :
    (k : ℝ≥0∞) * volume S ≤ Measure.hausdorffMeasure 1 (f '' S) := by
  have hpos : 0 < (k : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hk
  have hInj : InjOn f S := by
    intro x hx y hy he
    have H := h x hx y hy
    rw [he, dist_self] at H
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right H hpos)
  let g := Function.invFunOn f S
  have hLeft := hInj.leftInvOn_invFunOn
  have hLip : LipschitzOnWith k⁻¹ g (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    dsimp only [g]
    rw [hLeft hx, hLeft hy]
    change dist x y ≤ (k : ℝ)⁻¹ * dist (f x) (f y)
    rw [← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
    exact h x hx y hy
  have hM := hLip.hausdorffMeasure_image_le (d := 1) (by norm_num)
  rw [hInj.invFunOn_image (Subset.rfl), hausdorffMeasure_real, ENNReal.rpow_one,
    ENNReal.coe_inv hk] at hM
  have hK : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  calc
    _ ≤ (k : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹ * Measure.hausdorffMeasure 1 (f '' S)) :=
      by gcongr
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hK ENNReal.coe_ne_top, one_mul]

private theorem hausdorff_image_of_continuous_speed
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : ℝ → Y) (J : Set ℝ) (hf : ContinuousOn f J) (hInj : InjOn f J)
    (speed : ℝ → ℝ) (hspeed : ContinuousOn speed J) (hPos : ∀ t ∈ J, 0 < speed t)
    (hSpeed : ∀ t ∈ J, ∀ ε > 0, ∃ r > 0,
      ∀ x ∈ ball t r, ∀ y ∈ ball t r,
        (speed t - ε) * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ (speed t + ε) * dist x y)
    (S : Set ℝ) (hS : MeasurableSet S) (hSub : S ⊆ J) :
    Measure.hausdorffMeasure 1 (f '' S) = ∫⁻ t in S, ENNReal.ofReal (speed t) := by
  by_cases hJ : J.Nonempty
  · let H : Measure Y := Measure.hausdorffMeasure 1
    let ρ (x : ℝ) := ENNReal.ofReal (speed x)
    let ν := (volume : Measure ℝ).withDensity ρ
    change H (f '' S) = ∫⁻ t in S, ρ t
    rw [← withDensity_apply ρ hS]
    have hApprox (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
        H (f '' S) ≤ ENNReal.ofReal (1 + δ) * ν S ∧
        ν S ≤ ENNReal.ofReal (1 + δ) * H (f '' S) := by
      let ε (t : J) := δ * speed t / 4
      have hε (t : J) : 0 < ε t := div_pos (mul_pos hδ (hPos t t.property)) (by norm_num)
      have hFit (t : J) : 0 < speed t - ε t := by
        have hp : 0 < speed t := hPos t t.property
        have ht : δ * speed t < 1 * speed t := mul_lt_mul_of_pos_right hδ' hp
        dsimp [ε]
        linarith
      have hRatio (t : J) : speed t + ε t ≤ (1 + δ) * (speed t - ε t) := by
        have hb : 1 + δ / 4 ≤ (1 + δ) * (1 - δ / 4) := by
          nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ'.le)]
        have Ht := mul_le_mul_of_nonneg_right hb (hPos t t.property).le
        dsimp [ε]
        nlinarith only [Ht]
      have hBoth (t : J) :
          ∃ r > 0, (∀ x ∈ ball (t : ℝ) r, ∀ y ∈ ball (t : ℝ) r,
            (speed t - ε t) * dist x y ≤ dist (f x) (f y) ∧
            dist (f x) (f y) ≤ (speed t + ε t) * dist x y) ∧
            ∀ x ∈ J ∩ ball (t : ℝ) r, speed t - ε t ≤ speed x ∧ speed x ≤ speed t + ε t := by
        obtain ⟨r,hr,hD⟩ := hSpeed t t.property (ε t) (hε t)
        obtain ⟨s,hs,hC⟩ := Metric.continuousWithinAt_iff.mp (hspeed t t.property) (ε t) (hε t)
        refine ⟨min r s, lt_min hr hs, ?_, ?_⟩
        · intro x hx y hy
          exact hD x (ball_subset_ball (min_le_left _ _) hx) y
            (ball_subset_ball (min_le_left _ _) hy)
        · intro x hx
          have hd := hC hx.1 (lt_of_lt_of_le hx.2 (min_le_right _ _))
          rw [Real.dist_eq] at hd
          obtain ⟨hl,hu⟩ := abs_lt.mp hd
          exact ⟨by linarith, by linarith⟩
      choose r hr hD hC using hBoth
      let _ : Nonempty J := hJ.to_subtype
      obtain ⟨g,hg⟩ := (HereditarilyLindelofSpace.isLindelof J).indexed_countable_subcover
        (fun t : J => ball (t : ℝ) (r t)) (fun _ => isOpen_ball)
        (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr ⟨x,hx⟩)⟩)
      let B (n : ℕ) := ball (g n : ℝ) (r (g n))
      let A (n : ℕ) := disjointed (fun n => S ∩ B n) n
      have hAS (n : ℕ) : A n ⊆ S ∩ B n := disjointed_subset _ _
      have hAJ (n : ℕ) : A n ⊆ J := (hAS n).trans (inter_subset_left.trans hSub)
      have hAM : ∀ n, MeasurableSet (A n) :=
        MeasurableSet.disjointed fun n => hS.inter isOpen_ball.measurableSet
      have hAQ : (⋃ n, A n) = S := by
        change (⋃ n, disjointed (fun n => S ∩ B n) n) = S
        rw [iUnion_disjointed, ← inter_iUnion]
        exact inter_eq_left.mpr (hSub.trans hg)
      have hAD : Pairwise (Disjoint on A) := disjoint_disjointed _
      have hAIM (n : ℕ) : MeasurableSet (f '' A n) :=
        (hAM n).image_of_continuousOn_injOn (hf.mono (hAJ n)) (hInj.mono (hAJ n))
      have hAID : Pairwise (Disjoint on fun n => f '' A n) := by
        intro i j hij
        change Disjoint (f '' A i) (f '' A j)
        rw [disjoint_iff_inter_eq_empty, ← hInj.image_inter (hAJ i) (hAJ j),
          disjoint_iff_inter_eq_empty.mp (hAD hij), image_empty]
      have hL (n : ℕ) :
          H (f '' A n) ≤ ENNReal.ofReal (1 + δ) * ν (A n) ∧
          ν (A n) ≤ ENNReal.ofReal (1 + δ) * H (f '' A n) := by
        let t := g n
        let kl : ℝ≥0 := ⟨speed t - ε t, (hFit t).le⟩
        let ku : ℝ≥0 := ⟨speed t + ε t, add_nonneg (hPos t t.property).le (hε t).le⟩
        have hk : kl ≠ 0 := by
          intro hk
          have Hk : (kl : ℝ) = 0 := by exact_mod_cast hk
          exact (hFit t).ne' Hk
        have hUL : LipschitzOnWith ku f (A n) := LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
          (hD t x (hAS n hx).2 y (hAS n hy).2).2
        have hU := hUL.hausdorffMeasure_image_le (d := 1) (by norm_num)
        rw [ENNReal.rpow_one, hausdorffMeasure_real] at hU
        have hL := measure_le_hausdorff_image_of_lower_dist f (A n) kl hk fun x hx y hy =>
          (hD t x (hAS n hx).2 y (hAS n hy).2).1
        have hKl : (kl : ℝ≥0∞) = ENNReal.ofReal (speed t - ε t) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (hFit t).le]
          rfl
        have hKu : (ku : ℝ≥0∞) = ENNReal.ofReal (speed t + ε t) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (add_nonneg (hPos t t.property).le (hε t).le)]
          rfl
        refine ⟨hU.trans ?_, ?_⟩
        · rw [withDensity_apply _ (hAM n), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← setLIntegral_const, hKu]
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (hAM n)] with x hx
          change ENNReal.ofReal (speed t + ε t) ≤
            ENNReal.ofReal (1 + δ) * ENNReal.ofReal (speed x)
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          exact (hRatio t).trans (mul_le_mul_of_nonneg_left
            (hC t x ⟨hAJ n hx,(hAS n hx).2⟩).1 (by positivity))
        · have hScaled : ENNReal.ofReal (1 + δ) * ((kl : ℝ≥0∞) * volume (A n)) ≤
              ENNReal.ofReal (1 + δ) * H (f '' A n) := by gcongr
          refine le_trans ?_ hScaled
          rw [withDensity_apply _ (hAM n), ← mul_assoc, hKl,
            ← ENNReal.ofReal_mul (by positivity), ← setLIntegral_const (A n)]
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (hAM n)] with x hx
          exact ENNReal.ofReal_le_ofReal ((hC t x ⟨hAJ n hx,(hAS n hx).2⟩).2.trans (hRatio t))
      have hS₁ : H (f '' S) = ∑' n, H (f '' A n) := by
        rw [← hAQ, image_iUnion, measure_iUnion hAID hAIM]
      have hS₂ : ν S = ∑' n, ν (A n) := by rw [← hAQ, measure_iUnion hAD hAM]
      rw [hS₁, hS₂, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact ⟨ENNReal.tsum_le_tsum fun n => (hL n).1, ENNReal.tsum_le_tsum fun n => (hL n).2⟩
    have hNear : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) 1 :=
      (nhdsGT_basis (0 : ℝ)).mem_of_mem zero_lt_one
    have hLim : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ)) (𝓝[>] 0) (𝓝 1) := by
      have Hc : Continuous (fun δ : ℝ => ENNReal.ofReal (1 + δ)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
      simpa using Hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    have hLim' (C : ℝ≥0∞) : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ) * C)
         (𝓝[>] 0) (𝓝 C) := by
      simpa only [one_mul] using ENNReal.Tendsto.mul_const hLim (Or.inl one_ne_zero)
    exact le_antisymm
      (ge_of_tendsto (hLim' (ν S)) (hNear.mono fun δ hδ => (hApprox δ hδ.1 hδ.2).1))
      (ge_of_tendsto (hLim' (H (f '' S))) (hNear.mono fun δ hδ => (hApprox δ hδ.1 hδ.2).2))
  · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun hn => hJ (hn.mono hSub))
    simp [hEmpty]

/-- The physical Hausdorff measure of a Borel portion of an actual embedded
regular arc equals the integral of its hyperbolic speed on that portion. -/
theorem actual_quotient_arc_hausdorff_measure
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : ℝ → ℍ) (v : ℝ → ℂ) (J : Set ℝ)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ γ) J)
    (hγ : ∀ t ∈ J, HasStrictDerivAt (fun x => (γ x : ℂ)) (v t) t)
    (hV : ContinuousOn v J) (hNZ : ∀ t ∈ J, v t ≠ 0)
    (S : Set ℝ) (hS : MeasurableSet S) (hSub : S ⊆ J) :
    Measure.hausdorffMeasure 1 ((OrbitSurface.projection Γ ∘ γ) '' S) =
      ∫⁻ t in S, ENNReal.ofReal (‖v t‖ / (γ t).im) := by
  have hC : ContinuousOn γ J := fun t ht => ContinuousAt.continuousWithinAt
    (UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr (hγ t ht).hasStrictFDerivAt.continuousAt)
  refine hausdorff_image_of_continuous_speed (OrbitSurface.projection Γ ∘ γ) J
    ((OrbitSurface.continuous_projection Γ).comp_continuousOn hC) hInj
    (fun t => ‖v t‖ / (γ t).im) ?_ ?_ ?_ S hS hSub
  · exact hV.norm.div (UpperHalfPlane.continuous_im.comp_continuousOn hC) fun t _ => (γ t).im_pos.ne'
  · exact fun t ht => div_pos (norm_pos_iff.mpr (hNZ t ht)) (γ t).im_pos
  · exact fun t ht ε hε => actual_quotient_arc_has_two_point_speed Γ γ (v t) t (hγ t ht) ε hε


/-- Nonnegative functions on a physical arc integrate against the exact
hyperbolic arc density in its original parameter. -/
theorem actual_quotient_arc_hausdorff_lintegral
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : ℝ → ℍ) (v : ℝ → ℂ) (J : Set ℝ)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ γ) J)
    (hγ : ∀ t ∈ J, HasStrictDerivAt (fun x => (γ x : ℂ)) (v t) t)
    (hV : ContinuousOn v J) (hNZ : ∀ t ∈ J, v t ≠ 0)
    (S : Set ℝ) (hS : MeasurableSet S) (hSub : S ⊆ J)
    (G : OrbitSurface Γ → ℝ≥0∞) (hG : Measurable G) :
    let f := OrbitSurface.projection Γ ∘ γ
    (∫⁻ q in f '' S, G q ∂Measure.hausdorffMeasure 1) =
      ∫⁻ t in S, ENNReal.ofReal (‖v t‖ / (γ t).im) * G (f t) := by
  classical
  let f := OrbitSurface.projection Γ ∘ γ
  let ρ (t : ℝ) := ENNReal.ofReal (‖v t‖ / (γ t).im)
  let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
  let g := S.piecewise f (fun _ => OrbitSurface.projection Γ UpperHalfPlane.I)
  have hC : ContinuousOn γ J := fun t ht => ContinuousAt.continuousWithinAt
    (UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr (hγ t ht).hasStrictFDerivAt.continuousAt)
  have hf : ContinuousOn f J := (OrbitSurface.continuous_projection Γ).comp_continuousOn hC
  have hg : Measurable g := (hf.mono hSub).measurable_piecewise continuous_const.continuousOn hS
  have hR : ContinuousOn ρ J := ENNReal.continuous_ofReal.comp_continuousOn
    (hV.norm.div (UpperHalfPlane.continuous_im.comp_continuousOn hC) fun t _ => (γ t).im_pos.ne')
  have hρ : AEMeasurable ρ (volume.restrict S) := (hR.mono hSub).aemeasurable hS
  have hMap : Measure.map g ((volume.restrict S).withDensity ρ) = H.restrict (f '' S) := by
    apply Measure.ext
    intro T hT
    rw [Measure.map_apply hg hT, withDensity_apply _ (hg hT), Measure.restrict_restrict (hg hT),
      Measure.restrict_apply hT]
    have hST : MeasurableSet (g ⁻¹' T ∩ S) := (hg hT).inter hS
    have hImg : f '' (g ⁻¹' T ∩ S) = T ∩ f '' S := by
      ext q
      constructor
      · rintro ⟨t, ⟨ht, hs⟩, rfl⟩
        exact ⟨by simpa [g, hs] using ht, ⟨t,hs,rfl⟩⟩
      · rintro ⟨hT, t, hs, rfl⟩
        exact ⟨t, ⟨by simpa [g, hs] using hT, hs⟩, rfl⟩
    have hArc := actual_quotient_arc_hausdorff_measure Γ γ v J hInj hγ hV hNZ _
      hST (inter_subset_right.trans hSub)
    rw [hImg] at hArc
    exact hArc.symm
  change (∫⁻ q in f '' S, G q ∂H) = ∫⁻ t in S, ρ t * G (f t)
  rw [← hMap, lintegral_map hG hg]
  change (∫⁻ x, (G ∘ g) x ∂(volume.restrict S).withDensity ρ) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hρ (hG.comp hg).aemeasurable]
  apply setLIntegral_congr_fun hS
  intro t ht
  simp [g, ht, Function.comp_def]

end WP.V5.Local.ConformalWitness.AnchoredHull
