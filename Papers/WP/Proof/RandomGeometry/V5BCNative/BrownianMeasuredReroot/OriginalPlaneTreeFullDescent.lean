import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstDescent
import Batteries.Tactic.OpenPrivate

/-! Every clock has a full descent ray. A single choice realizes every
subsegment by the direct contour cost, even if the minimum is to its left. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open private least_time from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstDescent
open private infOn from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes

private theorem ray_prefix {z : C(I, ℝ)} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ depth z)
    (u : I) (hu : u ≤ ray z b) : z 0 - b ≤ z u := by
  by_cases h : z u ≤ z 0 - b
  · have he : ray z b ≤ u := (least_time z b).choose_spec.2 (h.trans (le_max_left _ _))
    rw [le_antisymm hu he, ray_read hb hb']
  · exact le_of_not_ge h

private theorem lift_cost (z : C(I, ℝ)) (f : C(I, I)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ depth (z.comp f)) :
    circleLabelCost 1 (extend z) (f (ray (z.comp f) a)) (f (ray (z.comp f) b)) ≤ b - a := by
  let w := z.comp f
  let u := ray w a
  let v := ray w b
  have he (x : I) : extend z x = z x :=
    congrArg (fun g : C(I, ℝ) => g x) (restrict_extend z)
  have hl : w 0 - b ≤ infOn (extend z) (uIcc (f u).val (f v).val) := by
    refine le_csInf ((show (uIcc (f u).val (f v).val).Nonempty from
      ⟨_, left_mem_uIcc⟩).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := intermediate_value_uIcc (a := u) (b := v)
      (continuous_subtype_val.comp f.continuous).continuousOn hx
    rw [uIcc_of_le (show u ≤ v from ray_mono w hab)] at hy
    change w 0 - b ≤ extend z (f y)
    rw [he]
    exact ray_prefix (ha.trans hab) hb y hy.2
  have h := le_max_of_le_left (c := infOn (extend z)
    (Icc 0 (min (f u).val (f v).val) ∪ Icc (max (f u).val (f v).val) 1)) hl
  change circleLabelCost 1 (extend z) (f u) (f v) ≤ _
  unfold circleLabelCost
  rw [he, he, show z (f u) = w 0 - a from ray_read ha (hab.trans hb),
    show z (f v) = w 0 - b from ray_read (ha.trans hab) hb]
  linarith only [h]

private def line (s t : I) : C(I, I) :=
  ⟨fun x => ⟨(1 - x.val) * s.val + x.val * t.val, by
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr x.property.2) s.property.1)
        (mul_nonneg x.property.1 t.property.1), by
      have h := mul_le_of_le_one_right (sub_nonneg.mpr x.property.2) s.property.2
      have h' := mul_le_of_le_one_right x.property.1 t.property.2
      linarith only [h, h']⟩, by fun_prop⟩

theorem exists_descent (z : C(I, ℝ)) (s : I) :
    ∃ x : ℝ → I, x 0 = s ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ z s + pathNegativeMinimum z →
      z (x a) - z (x b) = b - a ∧ circleLabelCost 1 (extend z) (x a) (x b) ≤ b - a := by
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty z.continuous.continuousOn
  let f := line s t
  have h₀ : f 0 = s := Subtype.ext (by simp [f, line])
  have h₁ : f 1 = t := Subtype.ext (by simp [f, line])
  let w := z.comp f
  have hm : depth w = z s + pathNegativeMinimum z := by
    have hu (u : I) : w 1 ≤ w u := by
      change z (f 1) ≤ z (f u)
      rw [h₁]
      exact ht (mem_univ _)
    rw [depth, pathNegativeMinimum_at w 1 hu, pathNegativeMinimum_at z t (fun u => ht (mem_univ u))]
    change z (f 0) + -z (f 1) = _
    rw [h₀, h₁]
  refine ⟨fun b => f (ray w b), (congrArg f (ray_zero w)).trans h₀, ?_⟩
  intro a b ha hab hb
  rw [← hm] at hb
  refine ⟨?_, lift_cost z f ha hab hb⟩
  change w (ray w a) - w (ray w b) = _
  rw [ray_read ha (hab.trans hb), ray_read (ha.trans hab) hb]
  ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
