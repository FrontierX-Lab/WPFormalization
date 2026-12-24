import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceTransfer
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Exact piecewise linear interpolation of the physical plane contour
labels and a continuous minimum functional on the compact unit interval. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

/-- The closed unit interval carries the full minimum, including either endpoint. -/
def pathNegativeMinimum (g : C(I, ℝ)) : ℝ := -sInf (Set.range g)

theorem pathNegativeMinimum_at (g : C(I, ℝ)) (x : I) (hx : ∀ y, g x ≤ g y) :
    pathNegativeMinimum g = -g x := by
  unfold pathNegativeMinimum
  exact congrArg Neg.neg (IsLeast.csInf_eq ⟨⟨x, rfl⟩, fun _ ⟨y, hy⟩ => hy ▸ hx y⟩)

private theorem path_min_at (g : C(I, ℝ)) : ∃ x : I, ∀ y, g x ≤ g y := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
  exact ⟨x, fun y => hx (mem_univ y)⟩

/-- Taking the negative minimum does not amplify uniform distance. -/
theorem pathNegativeMinimum_lipschitz : LipschitzWith 1 pathNegativeMinimum := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  obtain ⟨x, hx⟩ := path_min_at f
  obtain ⟨y, hy⟩ := path_min_at g
  have h₁ : dist (f x) (g x) ≤ dist f g := ContinuousMap.dist_apply_le_dist x
  have h₂ : dist (f y) (g y) ≤ dist f g := ContinuousMap.dist_apply_le_dist y
  rw [pathNegativeMinimum_at f x hx, pathNegativeMinimum_at g y hy,
    NNReal.coe_one, one_mul, Real.dist_eq]
  rw [Real.dist_eq] at h₁ h₂
  obtain ⟨h₁', _⟩ := abs_le.mp h₁
  obtain ⟨_, h₂'⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith [hx y], by linarith [hy x]⟩

private def lineAt (z : ℕ → ℝ) (u : ℝ) : ℝ :=
  z ⌊u⌋₊ + (u - ⌊u⌋₊) * (z (⌊u⌋₊ + 1) - z ⌊u⌋₊)

private theorem lineAt_natCast (z : ℕ → ℝ) (k : ℕ) : lineAt z k = z k := by
  simp [lineAt]

private theorem lineAt_interval (z : ℕ → ℝ) (k : ℕ) (u : ℝ)
    (hu : u ∈ Icc (k : ℝ) (k + 1)) :
    lineAt z u = z k + (u - k) * (z (k + 1) - z k) := by
  rcases hu.2.eq_or_lt with h | h
  · rw [h, ← Nat.cast_succ, lineAt_natCast, Nat.cast_succ]
    ring
  · unfold lineAt
    rw [(Nat.floor_eq_iff (le_trans (by positivity) hu.1)).mpr ⟨hu.1, h⟩]

private theorem lineAt_continuousOn (z : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (lineAt z) (Icc 0 (n : ℝ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Icc_self]
    exact continuousOn_singleton _ _
  | succ k ih =>
    rw [Nat.cast_succ, ← Icc_union_Icc_eq_Icc (show 0 ≤ (k : ℝ) by positivity)
      (show (k : ℝ) ≤ k + 1 by linarith)]
    refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    exact (show Continuous (fun u : ℝ => z k + (u - k) * (z (k + 1) - z k)) by
      fun_prop).continuousOn.congr (lineAt_interval z k)

private theorem lineAt_lower (z : ℕ → ℝ) (u b : ℝ) (hu : 0 ≤ u) (hb : ∀ k, b ≤ z k) :
    b ≤ lineAt z u := by
  let k := ⌊u⌋₊
  have h₀ : (k : ℝ) ≤ u := Nat.floor_le hu
  have h₁ : u < k + (1 : ℝ) := Nat.lt_floor_add_one u
  have hp := mul_nonneg (show 0 ≤ 1 - (u - k) by linarith) (sub_nonneg.mpr (hb k))
  have hq := mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr (hb (k + 1)))
  change b ≤ z k + (u - k) * (z (k + 1) - z k)
  linarith only [hp, hq]

variable {m : ℕ} (hm : 0 < m) (a : ℝ) (q : PlaneLabelledTree m)

local notation "SC" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (originalPlaneLabelledTreeContour hm q)

/-- The scaled, linearly interpolated head of the labelled tree. -/
def planeLabelPath : C(I, ℝ) :=
  let z := fun k => a * (L).label ((L).corner k)
  let t := fun x : I => ((2 * m : ℕ) : ℝ) * (x : ℝ)
  ⟨fun x => lineAt z (t x), by
    have h : Continuous t := continuous_const.mul continuous_subtype_val
    apply (lineAt_continuousOn z (2 * m)).comp_continuous h
    intro x
    exact ⟨mul_nonneg (by positivity) x.property.1,
      mul_le_of_le_one_right (by positivity) x.property.2⟩⟩

theorem planeLabelPath_grid (k : ℕ) (hk : k ≤ 2 * m) :
    planeLabelPath hm a q
      ⟨(k : ℝ) / ((2 * m : ℕ) : ℝ),
        div_nonneg (by positivity) (by positivity),
        (div_le_one (by positivity : (0 : ℝ) < ((2 * m : ℕ) : ℝ))).mpr
          (by exact_mod_cast hk)⟩ = a * (L).label ((L).corner k) := by
  change lineAt (fun j => a * (L).label ((L).corner j))
    (((2 * m : ℕ) : ℝ) * ((k : ℝ) / ((2 * m : ℕ) : ℝ))) = _
  rw [mul_div_cancel₀ _ (by positivity), lineAt_natCast]

theorem planeLabelPath_minimum (ha : 0 ≤ a) :
    pathNegativeMinimum (planeLabelPath hm a q) = a * finiteNegativeMinimum hm q := by
  obtain ⟨v, hv⟩ := (L).minimum_attained
  obtain ⟨i, hi⟩ := (SC).visits v
  have hi' : i.val ≤ 2 * m := by
    rw [← originalPlaneSpatialContour_duration q]
    exact i.isLt.le
  have h := planeLabelPath_grid hm a q i.val hi'
  rw [(SC).contour_corner_fin, hi, hv] at h
  have hL (x : I) : a * (L).minimum ≤ planeLabelPath hm a q x :=
    lineAt_lower (fun k => a * (L).label ((L).corner k)) (((2 * m : ℕ) : ℝ) * (x : ℝ)) _
      (mul_nonneg (by positivity) x.property.1)
      (fun _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (L).minimum_le _) ha)
  rw [pathNegativeMinimum_at (planeLabelPath hm a q) _ (fun y => h.le.trans (hL y)), h,
    finiteNegativeMinimum, Int.cast_neg, mul_neg]

/-- Exact finite head law on continuous paths. -/
def planeLabelPathLaw (a : ℝ) (n : ℕ) : ProbabilityMeasure C(I, ℝ) :=
  ⟨((uniformPlaneLabelledTree (n + 1)).map (planeLabelPath (Nat.succ_pos n) a)).toMeasure,
    inferInstance⟩

theorem planeLabelPathLaw_minimum (ha : 0 ≤ a) (n : ℕ) :
    (planeLabelPathLaw a n).map pathNegativeMinimum = negativeMinimumLaw a n := by
  apply Subtype.ext
  change (((uniformPlaneLabelledTree (n + 1)).map
      (planeLabelPath (Nat.succ_pos n) a)).toMeasure.map pathNegativeMinimum) =
    (((uniformPlaneLabelledTree (n + 1)).map (finiteNegativeMinimum (Nat.succ_pos n))).toMeasure.map
      (fun z : ℤ => a * z))
  rw [PMF.toMeasure_map _ _ pathNegativeMinimum_lipschitz.continuous.measurable,
    PMF.toMeasure_map _ _ (measurable_of_countable _), PMF.map_comp, PMF.map_comp]
  exact congrArg PMF.toMeasure (congrArg (fun f => PMF.map f (uniformPlaneLabelledTree (n + 1)))
    (funext fun t => planeLabelPath_minimum (Nat.succ_pos n) a t ha))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
