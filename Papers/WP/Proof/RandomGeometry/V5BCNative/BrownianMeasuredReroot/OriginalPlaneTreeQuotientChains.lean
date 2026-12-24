import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepresentatives
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceTightness

/-! Lift genuine tree graph paths into the limiting Brownian quotient.
The joint limit obeys the ball-chain condition with no path assumptions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open OddBridge LimitComparison

section Finite

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "G" => CyclicLabelledContour.successorGraph (FiniteLabelledContour.contour (C))

theorem representative_bound (s t : I) (x y : PlaneTreePoint q)
    (hs : represents hm q s x) (ht : represents hm q t y) :
    |slotDistance hm q s t - scale m * (G).dist x y| ≤ 2 * scale m := by
  let u := some (vertex hm q s)
  let v := some (vertex hm q t)
  have hu : (G).dist u x ≤ 1 := represents_dist hm q s x hs
  have hv : (G).dist v y ≤ 1 := represents_dist hm q t y ht
  have H (a b c : PlaneTreePoint q) : (G).dist a c ≤ (G).dist a b + (G).dist b c :=
    (C).repointed_successorGraph_connected.dist_triangle
  have h₁ : (G).dist u v ≤ (G).dist x y + 2 := by
    have h := H u x v
    have h' := H x y v
    rw [SimpleGraph.dist_comm (u := y) (v := v)] at h'
    omega
  have h₂ : (G).dist x y ≤ (G).dist u v + 2 := by
    have h := H x u y
    have h' := H u v y
    rw [SimpleGraph.dist_comm (u := x) (v := u)] at h
    omega
  have h₃ : ((G).dist u v : ℝ) ≤ (G).dist x y + 2 := by exact_mod_cast h₁
  have h₄ : ((G).dist x y : ℝ) ≤ (G).dist u v + 2 := by exact_mod_cast h₂
  change |scale m * (G).dist u v - _| ≤ _
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left h₄ (scale_pos m).le],
    by linarith only [mul_le_mul_of_nonneg_left h₃ (scale_pos m).le]⟩

end Finite

variable {m : ℕ → ℕ} {hm : ∀ n, 0 < m n} {q : ∀ n, PlaneLabelledTree (m n)}
  {e z : C(ℝ, ℝ)} {d : C(I × I, ℝ)}

local notation "P" => finiteCodeProjection 1 e z
local notation "J" =>
  fun n (p : I × I) => slotDistance (hm n) (q n) (Prod.fst p) (Prod.snd p)

theorem limit_chains (htop : Tendsto m atTop atTop)
    (hx : Tendsto (fun n => centeredShapePath (q n).1) atTop
      (𝓝 (originalNormalizedRadialUnitPath e)))
    (hz : Tendsto (fun n => planeLabelPath (hm n) (scale (m n)) (q n)) atTop
      (𝓝 (originalNormalizedRadialUnitPath z)))
    (h : TendstoUniformly (J) d atTop)
    (s t : I) (b : ℝ) (hb : d (s, t) < b) (r : ℝ) (hr : 0 < r) :
    SmallChain (P) {x | d (s, x) < b} r s t := by
  let δ := (b - d (s, t)) / 5
  have hδ : 0 < δ := div_pos (sub_pos.mpr hb) (by norm_num)
  have ha := markScale_tendsto.comp htop
  have he : Tendsto (fun n => legError (hm n) (q n) z) atTop (𝓝 0) := by
    simpa only [Function.comp_def, legError, dist_self, zero_add, mul_zero, add_zero] using!
      ((((hz.dist (tendsto_const_nhds (x := originalNormalizedRadialUnitPath z))).add ha).const_mul
        4).add ha)
  obtain ⟨n, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := ((((Metric.tendstoUniformly_iff.mp h δ hδ).and
    (ha.eventually (gt_mem_nhds hδ))).and (he.eventually (gt_mem_nhds hr))).and
    (eventual_same_step (hm := hm) (q := q) e z htop hx hr)).exists
  let c := originalPlaneLabelledTreeContour (hm n) (q n)
  let v (a : I) := some (vertex (hm n) (q n) a)
  apply chain_of_graph (x := v s) (y := v t) c.repointed_successorGraph_connected
    (represents (hm n) (q n)) _ (same_close _ _ _ _ h₃ h₄)
    (edge_close _ _ _ _ hr h₃) rfl rfl
  intro a u hu hud
  have hsu := representative_bound (hm n) (q n) s a (v s) u rfl hu
  have hu' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hud) (scale_pos (m n)).le
  have hs : dist (d (s, a)) (slotDistance (hm n) (q n) s a) < δ := h₁ (s, a)
  have ht : dist (d (s, t)) (slotDistance (hm n) (q n) s t) < δ := h₁ (s, t)
  rw [Real.dist_eq, abs_lt] at hs ht
  change scale (m n) < δ at h₂
  change _ ≤ slotDistance (hm n) (q n) s t at hu'
  change d (s, a) < b
  unfold δ at hs ht h₂
  linarith only [hs.2, ht.1, h₂, (abs_le.mp hsu).2, hu', hb]

private abbrev Path := C(I, ℝ)
private abbrev Triple := (Path × Path) × C(I × I, ℝ)

abbrev extend (x : Path) := extendDurationPath (zero_le_one : (0 : ℝ) ≤ 1) x

theorem restrict_extend (x : Path) : originalNormalizedRadialUnitPath (extend x) = x := by
  ext t
  change x (projIcc 0 1 zero_le_one t.val) = x t
  rw [projIcc_val]

abbrev projection (w : Triple) := finiteCodeProjection 1 (extend w.1.1) (extend w.1.2)

theorem ae_triple_geometry {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, (∀ x y z : I, w.2 (x, z) ≤ w.2 (x, y) + w.2 (y, z)) ∧
      (∀ x y : I, w.2 (x, y) ≤ dist (projection w x) (projection w y)) ∧
      (∀ s t : I, ∀ B : ℝ, w.2 (s, t) < B → ∀ r > 0,
        SmallChain (projection w) {x | w.2 (s, x) < B} r s t) := by
  have hi : ∀ᵐ p ∂unitSnakePairLaw.toMeasure, InnerUnique p.1 := by
    rw [unitSnakePairLaw, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff continuous_unitSnakePair.measurable.aemeasurable
      (measurable_fst measurableSet_innerUnique)).mpr ae_snake_innerUnique
  rw [← triple_limit_pair hφ hμ, ProbabilityMeasure.toMeasure_map] at hi
  filter_upwards [ae_approximating_triples hφ hμ, ae_of_ae_map measurable_fst.aemeasurable hi]
    with p hp h
  obtain ⟨m, q, hm, ht⟩ := hp
  have htop := (tendsto_add_atTop_nat 1).comp hm
  have hd := tendstoUniformly_slotDistance (q := q) (hm := fun n => Nat.succ_pos (m n))
    htop ht.snd_nhds
  have hx : Tendsto (fun n => centeredShapePath (q n).1) atTop
      (𝓝 (originalNormalizedRadialUnitPath (extend p.1.1))) := by
    rw [restrict_extend]
    exact ht.fst_nhds.fst_nhds
  have hz : Tendsto (fun n => planeLabelPath (Nat.succ_pos (m n)) (scale (m n + 1)) (q n)) atTop
      (𝓝 (originalNormalizedRadialUnitPath (extend p.1.2))) := by
    rw [restrict_extend]
    exact ht.fst_nhds.snd_nhds
  exact ⟨limit_triangle hd, limit_le_quotient htop hx hz hd (by rw [restrict_extend]; exact h),
    limit_chains htop hx hz hd⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
