import Papers.WP.Proof.Local.FilledCoverLimit

/-! Extract compactly supported cutoffs from finite observations of a proper space. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace WP.V5.Spectral.PlanarCutoffs
open SphereNet

set_option maxHeartbeats 1100000 in
-- The patch functions live on the closed ball and are extended by zero at the end.
/-- Sum the local squared costs, allowing arbitrary overlaps of the patches. -/
theorem disc_cover_on_ball {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [ProperSpace X] (o : X) (μ : Measure X)
    {n : ℕ} {δ d R E r B ε : ℝ} (hδ : 0 < δ) (hd : d < δ)
    (hr : R + 1 ≤ r) (hr₀ : 0 ≤ r) (hB : 0 ≤ B) (hE : E * B < ε) (hε : 0 < ε)
    (a : CoverData (closedBall o r) n δ E)
    (ha : SupportsCover n δ d R E ((fun x : closedBall o r => dist x.val o), dist) a)
    (hball : ∀ x : closedBall o r,
      μ (Subtype.val '' ball x (2 * δ)) ≤ ENNReal.ofReal B) :
    ∃ f : X → ℝ, HasCompactSupport f ∧ (∀ x ∈ ball o (min δ 1), f x = 1) ∧
      ∃ g : X → ℝ≥0∞, Measurable g ∧ (∫⁻ x, g x ∂μ) < ENNReal.ofReal ε ∧
        ∀ x, ∃ K : ℝ≥0, ENNReal.ofReal ((K : ℝ) ^ 2) ≤ g x ∧
          ∃ U ∈ 𝓝 x, LipschitzOnWith K f U := by
  classical
  obtain ⟨hOne,hZero,hCover,hDist,hPatch,hCost⟩ := ha
  let f (x : X) := if h : x ∈ closedBall o r then (a.1 ⟨x,h⟩).val else (0 : ℝ)
  have hf (x : closedBall o r) : f x.val = (a.1 x).val := by
    simp only [f, dite_eq_left x.property]
  have hf₀ (x : X) (hx : x ∉ closedBall o R) : f x = 0 := by
    simp only [f]
    split_ifs with h
    · exact hZero ⟨x,h⟩ (lt_of_not_ge (fun h' => hx (mem_closedBall.mpr h')))
    · rfl
  refine ⟨f, HasCompactSupport.intro (isCompact_closedBall o R) hf₀, ?_, ?_⟩
  · have hR : 0 ≤ R := by
      by_contra! h
      let u : closedBall o r := ⟨o, mem_closedBall_self hr₀⟩
      have h₁ := hOne u (by change dist o o < δ; simpa using hδ)
      have h₀ := hZero u (by change R < dist o o; simpa using h)
      exact one_ne_zero (h₁.symm.trans h₀)
    intro x hx
    obtain ⟨hxδ,hx₁⟩ := lt_min_iff.mp (mem_ball.mp hx)
    let u : closedBall o r := ⟨x, mem_closedBall.mpr (by linarith)⟩
    exact (hf u).trans (hOne u hxδ)
  let A (i : Fin n) := {x : closedBall o r | (a.2.1 x i).val < δ}
  let S (i : Fin n) := Subtype.val '' A i
  have hA (i : Fin n) : IsOpen (A i) := by
    have h : LipschitzWith 1 (fun x => (a.2.1 x i).val) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      exact hDist x y i
    exact isOpen_lt h.continuous continuous_const
  have hS (i : Fin n) : MeasurableSet (S i) :=
    (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).measurableSet_image'
      (hA i).measurableSet
  have hV (i : Fin n) : μ (S i) ≤ ENNReal.ofReal B := by
    by_cases h : (A i).Nonempty
    · obtain ⟨x,hx⟩ := h
      refine (measure_mono (image_mono ?_)).trans (hball x)
      intro y hy
      apply mem_ball.mpr
      have hxy := (hPatch y x i hy hx).1
      change dist y x ≤ _ at hxy
      exact hxy.trans_lt (by rw [two_mul]; exact add_lt_add hy hx)
    · simp [S, not_nonempty_iff_eq_empty.mp h]
  let w (i : Fin n) := (a.2.2 i).val ^ 2
  let G (i : Fin n) := (S i).indicator (fun _ => ENNReal.ofReal (w i))
  have hG (i : Fin n) : Measurable (G i) := measurable_const.indicator (hS i)
  refine ⟨fun x => ∑ i, G i x, Finset.univ.measurable_sum (fun i _ => hG i), ?_, ?_⟩
  · rw [lintegral_finsetSum Finset.univ (fun i _ => hG i)]
    calc
      _ ≤ ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal B := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [G]
        rw [lintegral_indicator (hS i), setLIntegral_const]
        exact mul_le_mul_right (hV i) _
      _ = ENNReal.ofReal ((∑ i, w i) * B) := by
        have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ => sq_nonneg _
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hw,
          ENNReal.ofReal_mul (Finset.sum_nonneg hw)]
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff hε).mpr
        ((mul_le_mul_of_nonneg_right hCost hB).trans_lt hE)
  · intro x
    by_cases hx : x ∈ ball o r
    · let u : closedBall o r := ⟨x, ball_subset_closedBall hx⟩
      obtain ⟨i,hi⟩ := hCover u
      have hu : u ∈ A i := hi.trans_lt hd
      have hs : x ∈ S i := ⟨u,hu,rfl⟩
      have hU : S i ∈ 𝓝 x := by
        obtain ⟨V,hV,hVA⟩ := (isOpen_induced_iff (f := Subtype.val)).mp (hA i)
        have hxV : x ∈ V := show u ∈ Subtype.val ⁻¹' V by rwa [hVA]
        refine mem_of_superset (inter_mem (closedBall_mem_nhds_of_mem hx) (hV.mem_nhds hxV)) ?_
        rintro y ⟨hy,hyV⟩
        exact ⟨⟨y,hy⟩, by rw [← hVA]; exact hyV, rfl⟩
      refine ⟨⟨(a.2.2 i).val,(a.2.2 i).property.1⟩, ?_, S i, hU, ?_⟩
      · have h := Finset.single_le_sum (f := fun j => G j x)
          (fun _ _ => zero_le) (Finset.mem_univ i)
        rw [show G i x = ENNReal.ofReal (w i) from indicator_of_mem hs _] at h
        exact h
      · apply LipschitzOnWith.of_dist_le_mul
        rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
        rw [Real.dist_eq, hf y, hf z]
        exact (hPatch y z i hy hz).2
    · have hxR : x ∈ (closedBall o R)ᶜ := by
        simp only [mem_ball, not_lt] at hx
        exact fun h => (show R < dist x o by linarith).not_ge (mem_closedBall.mp h)
      refine ⟨0, by simp, _, isClosed_closedBall.isOpen_compl.mem_nhds hxR, ?_⟩
      refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
      rw [hf₀ y hy, hf₀ z hz, dist_self]
      simp

open WP.V5.MeasuredGeometry WP.V5.Local.QuotientClassBorel

set_option maxHeartbeats 950000 in
-- Closed-ball measures and certificate metrics here use the actual representatives.
/-- Extract a compact cutoff and an integrable majorant for its local squared
Lipschitz constants. The root plateau fits inside every observed ball. -/
theorem disc_cover_extraction (X : ProperPointedMeasured) (δ : ℝ) (hδ : 0 < δ)
    (h : HasArbitrarilySmallCovers δ (toProperGHP X)) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : X → ℝ, HasCompactSupport f ∧ (∀ x ∈ ball X.root (min δ 1), f x = 1) ∧
      ∃ g : X → ℝ≥0∞, Measurable g ∧ (∫⁻ x, g x ∂X.measure) < ENNReal.ofReal ε ∧
        ∀ x, ∃ K : ℝ≥0, ENNReal.ofReal ((K : ℝ) ^ 2) ≤ g x ∧
          ∃ U ∈ 𝓝 x, LipschitzOnWith K f U := by
  let B := 6 * (5 * δ) ^ 2 + δ
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (div_pos hε hB)
  obtain ⟨r,R,E,hr,hE,hm⟩ := h j
  rw [measuredBall_mk_proved] at hm
  obtain ⟨hc,hv⟩ := hm
  obtain ⟨n,k,hc⟩ := mem_iUnion₂.mp hc
  let d := δ - 1 / ((k : ℝ) + 1)
  have hd : d < δ := sub_lt_self _ (by positivity)
  have hc' : toCompactGHP (X.closedBall r) ∈ certObservation n δ d R E := hc
  obtain ⟨a,ha⟩ := cert_of_mem_closure (X.closedBall r) (subset_closure hc')
  refine disc_cover_on_ball X.root X.measure hδ hd hr r.property hB.le
    ((lt_div_iff₀ hB).mp (hE.trans hj)) hε a ha ?_
  intro x
  have ht := volumeWindow_bound (X.closedBall r) hδ hv x
  change (X.measure.comap (Subtype.val : closedBall X.root (r : ℝ) → X))
    (ball x (2 * δ)) ≤ _ at ht
  rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet] at ht
  rw [show B = 6 * (5 * δ) ^ 2 + δ from rfl,
    ENNReal.ofReal_add (by positivity) hδ.le]
  exact ht

end WP.V5.Spectral.PlanarCutoffs
end
