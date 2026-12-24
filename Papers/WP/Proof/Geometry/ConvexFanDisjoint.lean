import Papers.WP.Proof.Geometry.ConvexFanCoverage

noncomputable section
open Set

namespace WP.Geometry.EuclideanConvexFan

def ray {m : ℕ} (p : Fin (m + 3) → ℂ) (i : Fin (m + 2)) : ℂ := p i.succ - p 0

def rayWeight {m : ℕ} (p : Fin (m + 3) → ℂ) (i : Fin (m + 2)) : ℝ :=
  cross (ray p 0) (ray p i) + cross (ray p i) (ray p (Fin.last (m + 1)))

def rayScore {m : ℕ} (p : Fin (m + 3) → ℂ) (i : Fin (m + 2)) : ℝ :=
  cross (ray p 0) (ray p i) / rayWeight p i

theorem ray_first_nonneg {m : ℕ} {p : Fin (m + 3) → ℂ} (hp : StrictConvexCycle p)
    (i : Fin (m + 2)) : 0 ≤ cross (ray p 0) (ray p i) := by
  have hh := edge_orient_nonneg hp 0 i.succ
  simpa only [finRotate_apply_zero, ray, orient, Fin.succ_zero_eq_one] using hh

theorem ray_first_pos {m : ℕ} {p : Fin (m + 3) → ℂ} (hp : StrictConvexCycle p)
    (i : Fin (m + 2)) (hi : i ≠ 0) : 0 < cross (ray p 0) (ray p i) := by
  have h₀ : i.succ ≠ (0 : Fin (m + 3)) := Fin.succ_ne_zero _
  have h₁ : i.succ ≠ finRotate (m + 3) 0 := by
    rw [finRotate_apply_zero, ← Fin.succ_zero_eq_one]
    exact fun he => hi (Fin.succ_injective _ he)
  have hh := hp 0 i.succ h₀ h₁
  simpa only [finRotate_apply_zero, ray, orient, Fin.succ_zero_eq_one] using hh

theorem ray_last_nonneg {m : ℕ} {p : Fin (m + 3) → ℂ} (hp : StrictConvexCycle p)
    (i : Fin (m + 2)) : 0 ≤ cross (ray p i) (ray p (Fin.last (m + 1))) := by
  have hh := edge_orient_nonneg hp (Fin.last (m + 2)) i.succ
  rw [finRotate_last, orient_cyclic] at hh
  exact hh

theorem extreme_rays_pos {m : ℕ} {p : Fin (m + 3) → ℂ} (hp : StrictConvexCycle p) :
    0 < cross (ray p 0) (ray p (Fin.last (m + 1))) :=
  ray_first_pos hp _ (by intro h; have := congrArg Fin.val h; simp at this)

theorem rayWeight_pos {m : ℕ} {p : Fin (m + 3) → ℂ} (hp : StrictConvexCycle p)
    (i : Fin (m + 2)) : 0 < rayWeight p i := by
  by_cases hi : i = 0
  · subst i
    simpa only [rayWeight, cross_self, zero_add] using extreme_rays_pos hp
  · exact add_pos_of_pos_of_nonneg (ray_first_pos hp i hi) (ray_last_nonneg hp i)

theorem cross_weight_identity (a b v w : ℂ) :
    cross a w * (cross a v + cross v b) - cross a v * (cross a w + cross w b) =
      cross a b * cross v w := by
  unfold cross
  ring

theorem rayScore_strictMono {m : ℕ} {p : Fin (m + 3) → ℂ} (hp : StrictConvexCycle p) :
    StrictMono (rayScore p) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  change cross (ray p 0) (ray p i.castSucc) / rayWeight p i.castSucc <
    cross (ray p 0) (ray p i.succ) / rayWeight p i.succ
  apply (div_lt_div_iff₀ (rayWeight_pos hp i.castSucc) (rayWeight_pos hp i.succ)).mpr
  have he := cross_weight_identity (ray p 0) (ray p (Fin.last (m + 1)))
    (ray p i.castSucc) (ray p i.succ)
  have hp' := mul_pos (extreme_rays_pos hp) (fan_orientation_pos hp i)
  change 0 < cross (ray p 0) (ray p (Fin.last (m + 1))) *
    cross (ray p i.castSucc) (ray p i.succ) at hp'
  change cross (ray p 0) (ray p i.succ) * rayWeight p i.castSucc -
    cross (ray p 0) (ray p i.castSucc) * rayWeight p i.succ = _ at he
  linarith

theorem rays_orientation_pos {m : ℕ} {p : Fin (m + 3) → ℂ} (hp : StrictConvexCycle p)
    (i j : Fin (m + 2)) (hij : i < j) : 0 < cross (ray p i) (ray p j) := by
  have h := rayScore_strictMono hp hij
  change cross (ray p 0) (ray p i) / rayWeight p i <
    cross (ray p 0) (ray p j) / rayWeight p j at h
  have hh := (div_lt_div_iff₀ (rayWeight_pos hp i) (rayWeight_pos hp j)).mp h
  have he := cross_weight_identity (ray p 0) (ray p (Fin.last (m + 1))) (ray p i) (ray p j)
  change cross (ray p 0) (ray p j) * rayWeight p i -
    cross (ray p 0) (ray p i) * rayWeight p j = _ at he
  by_contra hn
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (extreme_rays_pos hp).le (le_of_not_gt hn)
  linarith

theorem rays_orientation_nonneg {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) (i j : Fin (m + 2)) (hij : i ≤ j) :
    0 ≤ cross (ray p i) (ray p j) := by
  rcases hij.eq_or_lt with rfl | hij
  · simp
  · exact (rays_orientation_pos hp i j hij).le

theorem interiors_disjoint_of_lt {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) (i j : Fin (m + 1)) (hij : i < j) :
    Disjoint (interior (fanTriangle p i)) (interior (fanTriangle p j)) := by
  let a := p 0
  let b := p j.castSucc.succ
  have hab : a ≠ b := by
    intro he
    have hh := fan_orientation_pos hp j
    change 0 < orient a b (p j.succ.succ) at hh
    rw [he] at hh
    simp [orient] at hh
  have hleft : fanTriangle p i ⊆ {z | 0 ≤ orient b a z} := by
    apply convexHull_orient_nonneg
    intro z hz
    rcases hz with rfl | rfl | rfl
    · simp [a]
    · rw [orient_cyclic]
      exact rays_orientation_nonneg hp i.castSucc j.castSucc (by exact hij.le)
    · rw [orient_cyclic]
      exact rays_orientation_nonneg hp i.succ j.castSucc (by
        change i.val + 1 ≤ j.val
        exact hij)
  have hright : fanTriangle p j ⊆ {z | 0 ≤ orient a b z} := by
    apply convexHull_orient_nonneg
    intro z hz
    rcases hz with rfl | rfl | rfl
    · simp [a]
    · simp [b]
    · exact (fan_orientation_pos hp j).le
  apply disjoint_left.mpr
  intro z hi hj
  have hl := interior_orient_pos b a z hab.symm (interior_mono hleft hi)
  have hr := interior_orient_pos a b z hab (interior_mono hright hj)
  rw [orient_reverse] at hl
  linarith

theorem fan_interiors_pairwise_disjoint {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) :
    Pairwise (fun i j : Fin (m + 1) =>
      Disjoint (interior (fanTriangle p i)) (interior (fanTriangle p j))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact interiors_disjoint_of_lt hp i j hlt
  · exact (interiors_disjoint_of_lt hp j i hlt).symm

end WP.Geometry.EuclideanConvexFan
