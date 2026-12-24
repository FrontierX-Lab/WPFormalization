import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshExposure
/-! Squared distance minima and their first moment in the normal chart. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

variable [Fintype V] {T S : N.Face w} {a b : V → ℝ}

structure Mass (T : N.Face w) (a : V → ℝ) : Prop where
  pos : ∀ i, 0 ≤ a i
  total : ∑ i, a i = 1
  outside : ∀ i, i ∉ T.set → a i = 0

def objective (N : Net F V) (a : V → ℝ) (x : X) : ℝ :=
  ∑ i, a i * F.d x (N.site i) ^ 2

def moment (N : Net F V) (a : V → ℝ) (x : X) : ℂ :=
  ∑ i, a i • N.chart x i

theorem minimum_exists [CompactSpace X] [Nonempty X] (N : Net F V) (a : V → ℝ) :
    ∃ x, ∀ y, N.objective a x ≤ N.objective a y := by
  have hc : Continuous (N.objective a) := by
    unfold objective
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((F.ct (N.site i)).pow 2)
  obtain ⟨x, _, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨x, fun y => h (mem_univ y)⟩

def minimum [CompactSpace X] [Nonempty X] (N : Net F V) (a : V → ℝ) : X :=
  (N.minimum_exists a).choose

theorem minimal [CompactSpace X] [Nonempty X] (N : Net F V) (a : V → ℝ) (y : X) :
    N.objective a (N.minimum a) ≤ N.objective a y :=
  (N.minimum_exists a).choose_spec y

namespace Mass

theorem upper (h : Mass T a) {g : V → ℝ} {c : ℝ} (hg : ∀ i ∈ T.set, g i ≤ c) :
    ∑ i, a i * g i ≤ c := by
  calc
    _ ≤ ∑ i, a i * c := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ T.set
      · exact mul_le_mul_of_nonneg_left (hg i hi) (h.pos i)
      · simp [h.outside _ hi]
    _ = _ := by rw [← Finset.sum_mul, h.total, one_mul]

theorem lower (h : Mass T a) {g : V → ℝ} {c : ℝ} (hg : ∀ i ∈ T.set, c ≤ g i) :
    c ≤ ∑ i, a i * g i := by
  calc
    c = ∑ i, a i * c := by rw [← Finset.sum_mul, h.total, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ T.set
      · exact mul_le_mul_of_nonneg_left (hg i hi) (h.pos i)
      · simp [h.outside _ hi]

theorem total_moment (h : Mass T a) (hw : Good w) (hx : F.d x T.center ≤ 6) :
    ‖N.moment a x‖ ≤ 8 := by
  apply (norm_sum_le _ _).trans
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.pos _)]
  exact h.upper (fun i hi => T.chart_bound hw hx hi)

theorem expansion (h : Mass T a) (hw : Good w) (hx : F.d x T.center ≤ 6)
    (hy : F.d x y ≤ 30) :
    |N.objective a y - N.objective a x + 2 * ⟪F.log x y, N.moment a x⟫_ℝ -
      F.d x y ^ 2| ≤ ε * F.d x y ^ 2 := by
  let f := fun i => F.d y (N.site i) ^ 2 - F.d x (N.site i) ^ 2 +
    2 * ⟪F.log x y, N.chart x i⟫_ℝ - F.d x y ^ 2
  have hsum : ∑ i, a i * f i = N.objective a y - N.objective a x +
      2 * ⟪F.log x y, N.moment a x⟫_ℝ - F.d x y ^ 2 := by
    unfold objective moment f
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      inner_sum, real_inner_smul_right, ← Finset.sum_mul, h.total, one_mul]
    rw [Finset.mul_sum]
    congr 1
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [← hsum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul, abs_of_nonneg (h.pos _)]
  refine h.upper (fun i hi => ?_)
  exact F.expansion hy ((T.chart_bound hw hx hi).trans (by norm_num))

variable [CompactSpace X] [Nonempty X]

theorem near_minimum (h : Mass T a) (hw : Good w) :
    F.d (N.minimum a) T.center ≤ 4 := by
  have h₁ : N.objective a T.center ≤ 4 := by
    unfold objective
    apply h.upper
    intro i hi
    nlinarith [F.nn T.center (N.site i), T.radius hw hi]
  by_contra! h₂
  have h₃ : (F.d (N.minimum a) T.center - 2) ^ 2 ≤ N.objective a (N.minimum a) := by
    unfold objective
    apply h.lower
    intro i hi
    apply pow_le_pow_left₀ (by linarith)
    linarith [F.tri (N.minimum a) (N.site i) T.center, F.comm (N.site i) T.center,
      T.radius hw hi]
  nlinarith [N.minimal a T.center]

theorem improve (h : Mass T a) (hw : Good w) (hx : F.d x T.center ≤ 6) :
    N.objective a (N.minimum a) ≤ N.objective a x - ‖N.moment a x‖ ^ 2 / 2 := by
  let v := N.moment a x
  have hr : ‖(1 / 2 : ℝ) • v‖ ≤ 30 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [show ‖v‖ ≤ 8 from h.total_moment hw hx]
  obtain ⟨q, hq⟩ := F.onto x _ hr
  have hd : F.d x q ≤ 30 := by unfold Frame.d; rw [hq]; exact hr
  have he := (abs_le.mp (h.expansion hw hx hd)).2
  unfold Frame.d at he
  rw [hq, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at he
  unfold v at he
  rw [real_inner_self_eq_norm_sq] at he
  apply (N.minimal a q).trans
  nlinarith [mul_le_mul_of_nonneg_right F.small (sq_nonneg ‖N.moment a x‖)]

theorem balance (h : Mass T a) (hw : Good w) : N.moment a (N.minimum a) = 0 := by
  have hi := h.improve hw ((h.near_minimum hw).trans (by norm_num))
  exact norm_eq_zero.mp (by nlinarith)

theorem loss (h : Mass T a) (hw : Good w) (hx : F.d x T.center ≤ 6) :
    F.d x (N.minimum a) ^ 2 / 2 - 2 * F.d x (N.minimum a) * ‖N.moment a x‖ ≤
      N.objective a (N.minimum a) - N.objective a x := by
  have hy : F.d x (N.minimum a) ≤ 30 := by
    linarith [F.tri x T.center (N.minimum a), F.comm T.center (N.minimum a), h.near_minimum hw]
  have he := (abs_le.mp (h.expansion hw hx hy)).1
  have hi : ⟪F.log x (N.minimum a), N.moment a x⟫_ℝ ≤
      F.d x (N.minimum a) * ‖N.moment a x‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  nlinarith [mul_le_mul_of_nonneg_right F.small (sq_nonneg (F.d x (N.minimum a)))]

theorem distance_le (h : Mass T a) (hw : Good w) (hx : F.d x T.center ≤ 6) :
    F.d x (N.minimum a) ≤ 4 * ‖N.moment a x‖ := by
  by_contra! hn
  have hp : 0 < F.d x (N.minimum a) := lt_of_le_of_lt (by positivity) hn
  nlinarith [h.loss hw hx, N.minimal a x, mul_lt_mul_of_pos_left hn hp]

theorem moment_le (h : Mass T a) (hw : Good w) (hx : F.d x T.center ≤ 6) :
    ‖N.moment a x‖ ≤ 4 * F.d x (N.minimum a) := by
  by_contra! hn
  have hp : 0 < ‖N.moment a x‖ :=
    lt_of_le_of_lt (mul_nonneg (by norm_num) (F.nn _ _)) hn
  nlinarith [h.loss hw hx, h.improve hw hx, mul_lt_mul_of_pos_right hn hp,
    sq_nonneg (F.d x (N.minimum a))]

theorem minimum_eq (h : Mass T a) (hw : Good w) (hx : F.d x T.center ≤ 6)
    (hm : N.moment a x = 0) : N.minimum a = x := by
  have hh := h.distance_le hw hx
  rw [F.eq, hm, norm_zero, mul_zero, div_le_iff₀ F.scale, zero_mul] at hh
  exact (dist_eq_zero.mp (le_antisymm hh dist_nonneg)).symm

end Mass

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
