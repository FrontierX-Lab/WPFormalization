import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVerticalApproximation

/-! The deterministic limit of finite meshes. For fixed scales we
pass to the limit before increasing the number of subdivisions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison Boltzmann
variable {p : Observation} {A R S T : ℝ} {k j B : ℕ}
  {m : ℕ → ℕ} {x : ∀ r, Input (m r)}

theorem eventual_shadows (hm : Tendsto m atTop atTop)
    (hx : Tendsto (fun r => observe (m r) (x r)) atTop (𝓝 p))
    (hw : uniformInverse p.1)
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, controlled (Nat.succ_pos (m r)) (x r).1.1 η)
    (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in atTop, shadows (m r) (x r) p B ε := by
  filter_upwards [eventual_vertical (q := fun r => (x r).1.1)
    (hm := fun r => Nat.succ_pos (m r)) ((tendsto_add_atTop_nat 1).comp hm)
    hx.fst_nhds hw hc B ε hε] with r hr s t h
  exact hr (readVertex _ _ s) (readVertex _ _ t) s t h rfl rfl

theorem mesh_limit (hp : p.2 ≠ 0) (hw : uniformInverse p.1)
    (hm : Tendsto m atTop atTop)
    (hx : Tendsto (fun r => observe (m r) (x r)) atTop (𝓝 p))
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, controlled (Nat.succ_pos (m r)) (x r).1.1 η)
    (h : ∀ r, verticalMesh (m r) (x r) A k j B T) (hA : 0 < A) (hS : 0 ≤ S) :
    p ∉ largeDifference A k j T R S := by
  rintro ⟨h₀, h₁, hl, hs, hbad⟩
  let d := p.1.2 (0, p.2)
  let e := dist (proj p.1 0) (proj p.1 p.2) - (d + 2 * R + T * S)
  have he : 0 < e := sub_pos.mpr hbad
  have hmin : 0 < min (d - A⁻¹) (min (A - d)
      (min (A / 2 ^ k / 5) (min (A / 2 ^ j / 5) (e / (1 + 5 * 2 ^ j))))) := by
    exact lt_min (sub_pos.mpr h₀) (lt_min (sub_pos.mpr h₁) (by positivity))
  obtain ⟨ε, hε, hxε⟩ := exists_between hmin
  simp only [lt_min_iff, lt_div_iff₀ (by norm_num : (0 : ℝ) < 5),
    lt_div_iff₀ (show 0 < (1 : ℝ) + 5 * 2 ^ j by positivity)] at hxε
  obtain ⟨h₂, h₃, h₄, h₅, h₆⟩ := hxε
  have ha := markScale_tendsto.comp ((tendsto_add_atTop_nat 1).comp hm)
  obtain ⟨r, hap, hh, hscale⟩ := ((eventual_approximation hm hx hp ε hε).and
    ((eventual_shadows hm hx hw hc B ε hε).and (ha.eventually (gt_mem_nhds hε)))).exists
  have hD : |spanLength (m r) (x r) - d| ≤ ε := hap.2.1 0
  rw [abs_le] at hD
  have h₇ := mesh_bound hS hε (le_of_lt hscale) (by linarith only [h₂, hD])
    (by linarith only [h₃, hD]) (by linarith only [h₄]) (by linarith only [h₅])
    hap hl hs hh (h r)
  unfold e at h₆
  linarith only [h₆, h₇, hD]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
