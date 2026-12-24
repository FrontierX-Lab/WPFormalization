import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcNear
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSmallProjection

/-! Uniform comparison for all pairs whose unscaled graph distance
has bounded excess over their label drop. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open Boltzmann.Width

def uniformInverse (w : Boltzmann.Triple) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I,
    w.2 (s, t) ≤ δ → dist (projection w s) (projection w t) ≤ ε

theorem ae_uniformInverse {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, uniformInverse w := by
  filter_upwards [LimitComparison.ae_small_projection hφ hμ
    (show (1 : ℝ) / 2 < 3 / 4 by norm_num)] with w hw
  intro ε hε
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (3 : ℝ) / 4 by norm_num)
    (by norm_num)
  obtain ⟨j, hj, hj'⟩ := (hw.and (h.eventually (gt_mem_nhds hε))).exists
  exact ⟨_, by positivity, fun s t ht => (hj s t ht).trans hj'.le⟩

def controlled {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (η : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ scale m * d ≤ η ∧
    ¬largeRepeat (originalPlaneLabelledTreeContour hm q).contour d d

variable {m : ℕ → ℕ} {hm : ∀ n, 0 < m n} {q : ∀ n, PlaneLabelledTree (m n)}
  {w : Boltzmann.Triple}

theorem eventual_control (h₀ : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => planeTriple (hm n) (q n)) atTop (𝓝 w)) (hw : uniformInverse w)
    (hg : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, controlled (hm n) (q n) η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ d : ℕ, 0 < d ∧
      ¬largeRepeat (originalPlaneLabelledTreeContour (hm n) (q n)).contour d d ∧
      arcControl (hm n) (q n) (extend w.1.1) (extend w.1.2) d ε := by
  obtain ⟨δ, hδ, h⟩ := hw ε hε
  let η := min δ ε / 16
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ δ / 16 := by unfold η; gcongr; exact min_le_left _ _
  have h₂ : η ≤ ε / 16 := by unfold η; gcongr; exact min_le_right _ _
  have hu := tendstoUniformly_slotDistance (q := q) (hm := hm) h₀ ht.snd_nhds
  have hz : Tendsto (fun n => planeLabelPath (hm n) (scale (m n)) (q n)) atTop
      (𝓝 (originalNormalizedRadialUnitPath (extend w.1.2))) := by
    rw [restrict_extend]
    exact ht.fst_nhds.snd_nhds
  filter_upwards [hg η hη, (markScale_tendsto.comp h₀).eventually (gt_mem_nhds hη),
    Metric.tendstoUniformly_iff.mp hu η hη, Metric.tendsto_nhds.mp hz η hη]
    with n hn hs hd hz'
  obtain ⟨d, h₃, h₄, h₅⟩ := hn
  change scale (m n) < η at hs
  refine ⟨d, h₃, h₅, ?_, ?_⟩
  · intro s t hst
    apply h
    have hh := hd (s, t)
    rw [Real.dist_eq, abs_lt] at hh
    dsimp only at hh
    push_cast at hst
    linarith only [hη, h₁, h₄, hs, hst, hh.2]
  linarith only [hη, h₂, h₄, hs, hz']

local notation "L" n =>
  FiniteLabelledContour.contour (originalPlaneLabelledTreeContour (hm n) (q n))

theorem eventual_vertical (h₀ : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => planeTriple (hm n) (q n)) atTop (𝓝 w)) (hw : uniformInverse w)
    (hg : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, controlled (hm n) (q n) η)
    (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (v u : PlaneTreePoint (q n)) (s t : I),
      (((L n).successorGraph.dist v u : ℤ) + (L n).pointedLabel u - (L n).pointedLabel v ≤ B) →
      represents (hm n) (q n) s v → represents (hm n) (q n) t u →
      dist (projection w s) (projection w t) ≤ scale (m n) * (L n).successorGraph.dist v u + ε := by
  let η := ε / (2 * (B + 1 : ℕ))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [eventual_control h₀ ht hw hg η hη] with n hn
  obtain ⟨d, hd, h, hc⟩ := hn
  intro v u s t hb hs hu
  exact (vertical_projection (hm n) (q n) _ _ hc hd hη.le h v u hb hs hu).trans_eq
    (by unfold η; rw [mul_div_cancel₀ _ (by positivity)])

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
