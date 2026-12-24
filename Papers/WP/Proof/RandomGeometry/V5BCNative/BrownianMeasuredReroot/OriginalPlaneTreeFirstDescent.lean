import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeQuotientChains
import Batteries.Tactic.OpenPrivate

/-! A measurable first descent ray from time zero of the contour,
specified at every depth up to the minimum of the head path. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open private infOn from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes

private abbrev Path := C(I, ℝ)

def depth (z : Path) := z 0 + pathNegativeMinimum z

private def level (z : Path) (r : ℝ) := max (z 0 - r) (-pathNegativeMinimum z)

private theorem lower (z : Path) : ∃ t, z t = -pathNegativeMinimum z := by
  obtain ⟨t, _, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty z.continuous.continuousOn
  exact ⟨t, by rw [pathNegativeMinimum_at z t (fun y => h (mem_univ y)), neg_neg]⟩

private theorem least_time (z : Path) (r : ℝ) : ∃ t, IsLeast {s | z s ≤ level z r} t := by
  obtain ⟨t, ht⟩ := lower z
  have hc : IsClosed {s | z s ≤ level z r} := isClosed_le z.continuous continuous_const
  exact hc.isCompact.exists_isLeast ⟨t, ht.trans_le (le_max_right _ _)⟩

def ray (z : Path) (r : ℝ) : I := (least_time z r).choose

theorem measurable_ray : Measurable (fun p : Path × ℝ => ray p.1 p.2) := by
  apply measurable_of_Iic
  intro t
  let S := {p : (Path × ℝ) × I | p.2 ≤ t ∧ p.1.1 p.2 ≤ level p.1.1 p.1.2}
  have hc : IsClosed S := by
    have hl := pathNegativeMinimum_lipschitz.continuous
    unfold S level
    rw [ofPred_and]
    exact IsClosed.inter (isClosed_le continuous_snd continuous_const)
      (isClosed_le (by fun_prop) (by fun_prop))
  have he : (fun p : Path × ℝ => ray p.1 p.2) ⁻¹' Iic t = Prod.fst '' S := by
    ext p
    change ray p.1 p.2 ≤ t ↔ _
    obtain ⟨ha, hb⟩ := (least_time p.1 p.2).choose_spec
    exact ⟨fun h => ⟨(p, ray p.1 p.2), ⟨h, ha⟩, rfl⟩, by
      rintro ⟨⟨a, s⟩, ⟨hs, hh⟩, rfl⟩
      exact (hb hh).trans hs⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).measurableSet

theorem ray_zero (z : Path) : ray z 0 = 0 := by
  apply le_antisymm _ unitInterval.nonneg'
  apply (least_time z 0).choose_spec.2
  change z 0 ≤ max _ _
  exact le_max_of_le_left (by rw [sub_zero])

theorem ray_mono (z : Path) : Monotone (ray z) := by
  intro a b hab
  apply (least_time z a).choose_spec.2
  have h : z (ray z b) ≤ level z b := (least_time z b).choose_spec.1
  exact h.trans (max_le_max (sub_le_sub_left hab _) le_rfl)

theorem ray_read {z : Path} {r : ℝ} (hr : 0 ≤ r) (h : r ≤ depth z) :
    z (ray z r) = z 0 - r := by
  have he : level z r = z 0 - r := max_eq_left (by unfold depth at h; linarith)
  have ha : z (ray z r) ≤ level z r := (least_time z r).choose_spec.1
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' (show (0 : I) ≤ ray z r from unitInterval.nonneg')
    z.continuous.continuousOn (show z 0 - r ∈ Icc (z (ray z r)) (z 0) from
      ⟨ha.trans_eq he, sub_le_self _ hr⟩)
  have hb : ray z r ≤ s := (least_time z r).choose_spec.2 (hs'.trans he.symm).le
  rwa [le_antisymm hb hs.2]

theorem ray_cost {z : Path} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ depth z) :
    circleLabelCost 1 (extend z) (ray z a) (ray z b) ≤ b - a := by
  have he (x : I) : extend z x = z x := congrArg (fun f : Path => f x) (restrict_extend z)
  have hl : z 0 - b ≤ infOn (extend z) (uIcc (ray z a).val (ray z b).val) := by
    rw [uIcc_of_le (show (ray z a).val ≤ (ray z b).val from ray_mono z hab)]
    refine le_csInf ((nonempty_Icc.mpr (show (ray z a).val ≤ (ray z b).val from
      ray_mono z hab)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    let u : I := ⟨x, (ray z a).property.1.trans hx.1, hx.2.trans (ray z b).property.2⟩
    change z 0 - b ≤ extend z u
    rw [he]
    by_cases hu : z u ≤ z 0 - b
    · have h : ray z b ≤ u := (least_time z b).choose_spec.2 (hu.trans (le_max_left _ _))
      rw [le_antisymm (show u ≤ ray z b from hx.2) h, ray_read (ha.trans hab) hb]
    · exact le_of_not_ge hu
  unfold circleLabelCost
  rw [he, he, ray_read ha (hab.trans hb), ray_read (ha.trans hab) hb]
  have h := le_max_of_le_left (c := infOn (extend z)
    (Icc 0 (min (ray z a).val (ray z b).val) ∪ Icc (max (ray z a).val (ray z b).val) 1)) hl
  linarith only [h]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
