import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Positive four-cusp Fricke triples, summation of their trace gaps, and the
actual signed exchange identity for the two parabolic diagonals. -/

noncomputable section
set_option autoImplicit false

/-! The parabolic four-ended Fricke equation in half-length trace
variables. The complement of the two endpoint weights of a directed
edge is small relative to its own mass, uniformly over all directions. -/

section

namespace WP.V5.GenuineChildCut.FourCusp

/-- The polynomial of the three positive internal traces with four
parabolic peripheral traces equal to two. -/
def fricke (x y z : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 + z ^ 2 - x * y * z + 8 * (x + y + z) + 28

theorem fricke_halfTrace_factor (x y z : ℝ) :
    fricke (x ^ 2 - 2) (y ^ 2 - 2) (z ^ 2 - 2) =
      (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z) * (x ^ 2 + y ^ 2 + z ^ 2 + x * y * z) := by
  unfold fricke
  ring

/-- Positive half-traces satisfy the Markoff relation exactly. -/
theorem fricke_halfTrace_eq (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : fricke (x ^ 2 - 2) (y ^ 2 - 2) (z ^ 2 - 2) = 0) :
    x ^ 2 + y ^ 2 + z ^ 2 = x * y * z := by
  rw [fricke_halfTrace_factor, mul_eq_zero] at h
  exact sub_eq_zero.mp (h.resolve_right (by positivity))

/-- Vieta exchange on the original four-parabolic Fricke surface takes
the same orientation of the positive half-traces. -/
theorem fricke_exchange (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    (y ^ 2 - 2) * (z ^ 2 - 2) - 8 - (x ^ 2 - 2) = (y * z - x) ^ 2 - 2 := by
  linear_combination -2 * h

/-- The positive half-trace of a physical internal length. -/
def halfTrace (l : ℝ) : ℝ := Real.exp (l / 4) + Real.exp (-(l / 4))

theorem halfTrace_sq (l : ℝ) : halfTrace l ^ 2 - 2 = 2 * Real.cosh (l / 2) := by
  have h (z : ℝ) : Real.exp z ^ 2 = Real.exp (2 * z) := by
    rw [two_mul, Real.exp_add, sq]
  have e : Real.exp (l / 4) * Real.exp (-(l / 4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [halfTrace, add_sq, h, h, Real.cosh_eq, show 2 * (l / 4) = l / 2 by ring,
    show 2 * -(l / 4) = -(l / 2) by ring]
  linear_combination 2 * e

theorem two_lt_halfTrace (l : ℝ) (hl : 0 < l) : 2 < halfTrace l := by
  have hh : 1 < Real.exp (l / 4) := Real.one_lt_exp_iff.mpr (by positivity)
  rw [halfTrace, Real.exp_neg]
  have h := sq_pos_of_pos (sub_pos.mpr hh)
  apply (mul_lt_mul_iff_left₀ (Real.exp_pos (l / 4))).mp
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne']
  nlinarith

/-- Half of the four-cusp gap in the half-trace variable. -/
def halfGap (x : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 / x ^ 2)) / 2

theorem halfGap_facts {x : ℝ} (hx : 2 < x) :
    0 < halfGap x ∧ halfGap x < 1 / 2 ∧ halfGap x * (1 - halfGap x) = 1 / x ^ 2 := by
  have hsq : 4 < x ^ 2 := by nlinarith
  have hx0 : 0 < x := by linarith
  have hpos : 0 < 1 - 4 / x ^ 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hsq)
  have hs := Real.sqrt_pos.mpr hpos
  have hlt : Real.sqrt (1 - 4 / x ^ 2) < 1 := by
    rw [Real.sqrt_lt hpos.le zero_le_one, one_pow]
    exact sub_lt_self _ (by positivity)
  have he := Real.sq_sqrt hpos.le
  unfold halfGap
  refine ⟨by linarith, by linarith, ?_⟩
  linear_combination (-1 / 4 : ℝ) * he

theorem halfGap_le {x : ℝ} (hx : 2 < x) : halfGap x ≤ 2 / x ^ 2 := by
  obtain ⟨h₁, h₂, he⟩ := halfGap_facts hx
  rw [show 2 / x ^ 2 = 2 * (1 / x ^ 2) by ring, ← he]
  nlinarith

/-- The smaller quadratic root has the physical normalized cusp formula. -/
theorem halfGap_halfTrace (l : ℝ) (hl : 0 < l) :
    halfGap (halfTrace l) = (1 + Real.exp (l / 2))⁻¹ := by
  let a := Real.exp (l / 4)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (by positivity)
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hE : Real.exp (l / 2) = a ^ 2 := by
    rw [show l / 2 = l / 4 + l / 4 by ring, Real.exp_add]
    exact (sq a).symm
  have ht : halfTrace l = (1 + a ^ 2) / a := by
    rw [halfTrace, Real.exp_neg]
    change a + a⁻¹ = _
    field_simp
    ring
  let t := (1 + a ^ 2)⁻¹
  have htlt : t < 1 / 2 := by
    rw [show t = 1 / (1 + a ^ 2) from (one_div _).symm]
    exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  have he : t * (1 - t) = 1 / halfTrace l ^ 2 := by
    rw [ht]
    unfold t
    field_simp
    ring
  obtain ⟨_, hb, he'⟩ := halfGap_facts (two_lt_halfTrace l hl)
  rw [hE]
  have hmul : (halfGap (halfTrace l) - t) * (1 - (halfGap (halfTrace l) + t)) = 0 := by
    linear_combination he' - he
  exact (mul_eq_zero.mp hmul).resolve_right (by linarith) |> sub_eq_zero.mp

end WP.V5.GenuineChildCut.FourCusp

end

/-! A uniform relative error for the two endpoint weights of each outgoing
Markoff edge, including the central equality case of the Vieta move. -/

section

namespace WP.V5.GenuineChildCut.FourCusp

private theorem relative_error {w a b M : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    (ha : 0 < a) (ha' : a < 1 / 2) (hb : 0 < b) (hb' : b < 1 / 2)
    (hM : 2 < M) (hmin : a ≤ 2 / M ^ 2 ∨ b ≤ 2 / M ^ 2)
    (h : w * (1 - w) = a * (1 - a) + b * (1 - b)) :
    0 ≤ w - (a + b) ∧ w - (a + b) ≤ 4 / M * w := by
  have hM₀ : 0 < M := by linarith
  have hs : a + b < 1 / 2 := by
    nlinarith [mul_pos ha (sub_pos.mpr ha'), mul_pos hb (sub_pos.mpr hb'),
      sq_nonneg (w - 1 / 2)]
  let d := w - (a + b)
  have hid : d * (1 - w - (a + b)) = 2 * a * b := by
    unfold d
    linear_combination h
  have hd : 0 < d := by
    exact pos_of_mul_pos_left (hid.symm ▸ (show 0 < 2 * a * b by positivity))
      (by linarith : 0 ≤ 1 - w - (a + b))
  have haw : a ≤ w := by unfold d at hd; linarith
  have hbw : b ≤ w := by unfold d at hd; linarith
  have hprod : 2 * a * b ≤ 4 / M ^ 2 * w := by
    rcases hmin with hmin | hmin
    · calc
        _ ≤ 2 * (2 / M ^ 2) * w := by gcongr
        _ = _ := by ring
    · calc
        _ ≤ 2 * w * (2 / M ^ 2) := by gcongr
        _ = _ := by ring
  refine ⟨hd.le, ?_⟩
  change d ≤ _
  have hfull : d * (1 - 2 * w + d) ≤ 4 / M ^ 2 * w := by
    rw [show 1 - 2 * w + d = 1 - w - (a + b) by unfold d; ring, hid]
    exact hprod
  by_cases hlow : w ≤ 1 / 4
  · have hshort : d ≤ 8 / M ^ 2 * w := by
      have hstep : d * (1 / 2) ≤ d * (1 - 2 * w + d) :=
        mul_le_mul_of_nonneg_left (by linarith) hd.le
      rw [show 8 / M ^ 2 * w = 2 * (4 / M ^ 2 * w) by ring]
      linarith
    refine hshort.trans (mul_le_mul_of_nonneg_right ?_ hw.le)
    rw [div_le_div_iff₀ (by positivity) hM₀]
    nlinarith [mul_nonneg hM₀.le (sub_nonneg.mpr hM.le)]
  · have hd2 : d ^ 2 ≤ 4 / M ^ 2 * w := by
      nlinarith [mul_nonneg hd.le (by linarith : 0 ≤ 1 - 2 * w)]
    have h4 : 4 ≤ 16 * w := by linarith
    have hsq : d ^ 2 ≤ (4 / M * w) ^ 2 := by
      refine hd2.trans ?_
      rw [show (4 / M * w) ^ 2 = (16 * w) / M ^ 2 * w by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 (sq_nonneg _)) hw.le
    exact le_of_sq_le_sq hsq (by positivity)

/-- The two endpoint weights of a trace edge differ from its mass by at
most a relative factor four over its larger endpoint. -/
theorem halfGap_edge_error {x y z : ℝ} (hx : 0 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) (hs : 2 * x ≤ y * z) :
    0 ≤ x / (y * z) - (halfGap y + halfGap z) ∧
      x / (y * z) - (halfGap y + halfGap z) ≤ 4 / max y z * (x / (y * z)) := by
  have hy₀ : 0 < y := by linarith
  have hz₀ : 0 < z := by linarith
  obtain ⟨ay, by', ey⟩ := halfGap_facts hy
  obtain ⟨az, bz, ez⟩ := halfGap_facts hz
  have hhalf : x / (y * z) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hmax : 2 < max y z := lt_of_lt_of_le hy (le_max_left _ _)
  refine relative_error (by positivity) hhalf ay by' az bz hmax ?_ ?_
  · rcases le_total y z with hYZ | hZY
    · rw [max_eq_right hYZ]
      exact Or.inr (halfGap_le hz)
    · rw [max_eq_left hZY]
      exact Or.inl (halfGap_le hy)
  · rw [ey, ez]
    field_simp
    nlinarith

end WP.V5.GenuineChildCut.FourCusp

end

/-! A directed four-cusp trace edge is indexed by the old opposite
half-trace and the two retained half-traces. A Vieta move replaces the
first one. The two child masses sum exactly to the parent mass. -/

section

open Filter
open scoped Topology

namespace WP.V5.GenuineChildCut.FourCusp

/-- Directed edges of the positive Markoff tree with a common strict
lower bound on all three traces, oriented away from a central triple. -/
structure TraceEdge (m : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  lower : 2 < m
  hx : m ≤ x
  hy : m ≤ y
  hz : m ≤ z
  markoff : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z
  outgoing : 2 * x ≤ y * z

namespace TraceEdge

variable {m : ℝ} (e : TraceEdge m)

/-- The new opposite positive half-trace. -/
def across : ℝ := e.y * e.z - e.x

/-- The larger of the two retained half-traces. -/
def size : ℝ := max e.y e.z

/-- Directed mass of the edge. -/
def weight : ℝ := e.x / (e.y * e.z)

theorem x_gt : 2 < e.x := e.lower.trans_le e.hx

theorem y_gt : 2 < e.y := e.lower.trans_le e.hy

theorem z_gt : 2 < e.z := e.lower.trans_le e.hz

theorem size_gt : 2 < e.size := e.y_gt.trans_le (le_max_left _ _)

theorem weight_pos : 0 < e.weight :=
  div_pos (zero_lt_two.trans e.x_gt)
    (mul_pos (zero_lt_two.trans e.y_gt) (zero_lt_two.trans e.z_gt))

theorem across_growth : m / 2 * e.size ≤ e.across := by
  have h : m * e.size ≤ e.y * e.z := by
    unfold size
    rcases le_total e.y e.z with h | h
    · rw [max_eq_right h]
      exact mul_le_mul_of_nonneg_right e.hy (zero_lt_two.trans e.z_gt).le
    · rw [max_eq_left h, mul_comm m]
      exact mul_le_mul_of_nonneg_left e.hz (zero_lt_two.trans e.y_gt).le
  unfold across
  linarith [e.outgoing]

theorem size_lt_across : e.size < e.across := by
  exact lt_of_lt_of_le
    (lt_mul_of_one_lt_left (zero_lt_two.trans e.size_gt) (by linarith [e.lower]))
    e.across_growth

theorem y_lt_across : e.y < e.across :=
  (le_max_left e.y e.z).trans_lt e.size_lt_across

theorem z_lt_across : e.z < e.across :=
  (le_max_right e.y e.z).trans_lt e.size_lt_across

private theorem exchanged :
    e.y ^ 2 + e.z ^ 2 + e.across ^ 2 = e.y * e.z * e.across := by
  unfold across
  linear_combination e.markoff

/-- Exchange the old opposite trace and point away from the retained
trace on the first side. -/
def left : TraceEdge m where
  x := e.y
  y := e.z
  z := e.across
  lower := e.lower
  hx := e.hy
  hy := e.hz
  hz := e.hy.trans e.y_lt_across.le
  markoff := e.exchanged
  outgoing := mul_le_mul e.z_gt.le e.y_lt_across.le
    (zero_lt_two.trans e.y_gt).le (zero_lt_two.trans e.z_gt).le

/-- The child directed away from the other retained trace. -/
def right : TraceEdge m where
  x := e.z
  y := e.y
  z := e.across
  lower := e.lower
  hx := e.hz
  hy := e.hy
  hz := e.hz.trans e.z_lt_across.le
  markoff := by rw [add_comm (e.z ^ 2), mul_comm e.z e.y]; exact e.exchanged
  outgoing := mul_le_mul e.y_gt.le e.z_lt_across.le
    (zero_lt_two.trans e.z_gt).le (zero_lt_two.trans e.y_gt).le

theorem left_size : e.left.size = e.across := max_eq_right e.z_lt_across.le

theorem right_size : e.right.size = e.across := max_eq_right e.y_lt_across.le

/-- The flux of the two new outward edges is the flux of the old edge. -/
theorem split : e.left.weight + e.right.weight = e.weight := by
  have hy := zero_lt_two.trans e.y_gt
  have hz := zero_lt_two.trans e.z_gt
  have ha := hy.trans e.y_lt_across
  change e.y / (e.z * e.across) + e.z / (e.y * e.across) = e.x / (e.y * e.z)
  field_simp
  unfold across
  nlinarith [e.markoff]

/-- Endpoint sum on the boundary remaining after exactly n full levels. -/
def frontier : ℕ → TraceEdge m → ℝ
  | 0, e => halfGap e.y + halfGap e.z
  | n + 1, e => frontier n e.left + frontier n e.right

/-- Sum of whole gaps at all traces introduced in the first n levels. -/
def introduced : ℕ → TraceEdge m → ℝ
  | 0, _ => 0
  | n + 1, e => 2 * halfGap e.across + introduced n e.left + introduced n e.right

theorem frontier_eq (n : ℕ) :
    frontier n e = halfGap e.y + halfGap e.z + introduced n e := by
  induction n generalizing e with
  | zero => simp [frontier, introduced]
  | succ n ih =>
    rw [frontier, ih, ih, introduced]
    change halfGap e.z + halfGap e.across + introduced n e.left +
      (halfGap e.y + halfGap e.across + introduced n e.right) = _
    ring

private theorem ratio_le : 4 / e.across ≤ 4 / e.size * (2 / m) := by
  have hm := zero_lt_two.trans e.lower
  have hs := zero_lt_two.trans e.size_gt
  have ha := hs.trans e.size_lt_across
  field_simp
  nlinarith [e.across_growth]

/-- The error is geometrically small relative to the total mass of the
initial edge. This estimate does not multiply by the number of leaves. -/
theorem frontier_error (n : ℕ) :
    0 ≤ e.weight - frontier n e ∧
      e.weight - frontier n e ≤ (4 / e.size) * (2 / m) ^ n * e.weight := by
  induction n generalizing e with
  | zero =>
    rw [frontier, pow_zero, mul_one]
    exact halfGap_edge_error (zero_lt_two.trans e.x_gt) e.y_gt e.z_gt e.markoff e.outgoing
  | succ n ih =>
    obtain ⟨hl, hL⟩ := ih e.left
    obtain ⟨hr, hR⟩ := ih e.right
    rw [e.left_size] at hL
    rw [e.right_size] at hR
    rw [frontier, ← e.split]
    constructor
    · linarith
    have hm := zero_lt_two.trans e.lower
    calc
      _ ≤ 4 / e.across * (2 / m) ^ n * (e.left.weight + e.right.weight) := by
        linarith
      _ ≤ 4 / e.size * (2 / m) * (2 / m) ^ n * (e.left.weight + e.right.weight) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right e.ratio_le (by positivity))
          (add_pos e.left.weight_pos e.right.weight_pos).le
      _ = _ := by rw [pow_succ]; ring

/-- The entire edge mass is exhausted by the endpoint and introduced gaps. -/
theorem frontier_tendsto : Tendsto (fun n => frontier n e) atTop (𝓝 e.weight) := by
  have hm := zero_lt_two.trans e.lower
  have hr : 2 / m < 1 := (div_lt_one hm).mpr e.lower
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  have h := squeeze_zero (fun n => (e.frontier_error n).1) (fun n => (e.frontier_error n).2)
    (by simpa only [mul_zero, zero_mul] using (hp.const_mul (4 / e.size)).mul_const e.weight)
  simpa only [sub_sub_cancel, sub_zero] using
    ((tendsto_const_nhds (x := e.weight)).sub h)

end TraceEdge
end WP.V5.GenuineChildCut.FourCusp

end

/-! A list of left/right choices encodes an introduced positive trace.
Summing over all words exhausts the flux in a given directed sector. -/

section

open Filter
open scoped Topology

namespace WP.V5.GenuineChildCut.FourCusp

private def prepend (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

private theorem prepend_apply (b : Bool) (w : List Bool) : prepend b w = b :: w := rfl

private def balls : ℕ → Finset (List Bool)
  | 0 => ∅
  | n + 1 => insert [] ((balls n).map (prepend false) ∪ (balls n).map (prepend true))

private theorem mem_balls_iff (n : ℕ) (w : List Bool) : w ∈ balls n ↔ w.length < n := by
  induction n generalizing w with
  | zero => simp [balls]
  | succ n ih =>
    rcases w with _ | ⟨b, w⟩
    · simp [balls]
    · cases b <;> simp [balls, Finset.mem_map, prepend_apply, ih]

private theorem balls_tendsto : Tendsto balls atTop atTop := by
  refine tendsto_atTop.2 fun u => ?_
  filter_upwards [eventually_ge_atTop (u.sup List.length + 1)] with n hn
  intro w hw
  exact (mem_balls_iff n w).mpr
    (lt_of_le_of_lt (Finset.le_sup (f := List.length) hw) (Nat.lt_of_succ_le hn))

namespace TraceEdge

variable {m : ℝ} (e : TraceEdge m)

/-- Follow the given finite sequence of outward Vieta exchanges. -/
def follow : List Bool → TraceEdge m → TraceEdge m
  | [], e => e
  | false :: w, e => follow w e.left
  | true :: w, e => follow w e.right

/-- Full normalized four-cusp gap of the new trace at this word. -/
def wordGap (w : List Bool) : ℝ := 2 * halfGap (follow w e).across

theorem wordGap_pos (w : List Bool) : 0 < e.wordGap w := by
  have h := ((follow w e).size_gt.trans (follow w e).size_lt_across)
  exact mul_pos zero_lt_two (halfGap_facts h).1

private theorem balls_sum (n : ℕ) :
    ∑ w ∈ balls n, e.wordGap w = introduced n e := by
  induction n generalizing e with
  | zero => simp [balls, introduced]
  | succ n ih =>
    have hd : Disjoint ((balls n).map (prepend false)) ((balls n).map (prepend true)) := by
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hw'
      change true :: q = false :: p at hq
      cases hq
    have hn : [] ∉ (balls n).map (prepend false) ∪ (balls n).map (prepend true) := by
      simp [Finset.mem_map, prepend_apply]
    rw [balls, Finset.sum_insert hn, Finset.sum_union hd, Finset.sum_map, Finset.sum_map]
    change 2 * halfGap e.across +
      ((∑ w ∈ balls n, e.left.wordGap w) + ∑ w ∈ balls n, e.right.wordGap w) = _
    rw [ih, ih, introduced, add_assoc]

private theorem partial_le (n : ℕ) :
    (∑ w ∈ balls n, e.wordGap w) ≤ e.weight := by
  have h := (e.frontier_error n).1
  rw [e.frontier_eq] at h
  rw [e.balls_sum]
  linarith [(halfGap_facts e.y_gt).1, (halfGap_facts e.z_gt).1]

/-- Exhausting a sector by all finite words leaves exactly the two
half-gaps associated to its endpoints. -/
theorem wordGap_hasSum :
    HasSum e.wordGap (e.weight - (halfGap e.y + halfGap e.z)) := by
  have hn : 0 ≤ e.wordGap := fun w => (e.wordGap_pos w).le
  have hsum : Summable e.wordGap := by
    refine summable_of_sum_le hn (c := e.weight) ?_
    intro u
    obtain ⟨n, hle⟩ := (balls_tendsto.eventually (eventually_ge_atTop u)).exists
    exact (Finset.sum_mono_set_of_nonneg hn hle).trans (e.partial_le n)
  have h₁ : Tendsto (fun n => ∑ w ∈ balls n, e.wordGap w) atTop (𝓝 (∑' w, e.wordGap w)) :=
    hsum.hasSum.comp balls_tendsto
  have h₂ : Tendsto (fun n => ∑ w ∈ balls n, e.wordGap w) atTop
      (𝓝 (e.weight - (halfGap e.y + halfGap e.z))) := by
    have h := e.frontier_tendsto.sub_const (halfGap e.y + halfGap e.z)
    simp_rw [e.balls_sum]
    simpa only [e.frontier_eq, add_sub_cancel_left] using h
  rw [← tendsto_nhds_unique h₁ h₂]
  exact hsum.hasSum

end TraceEdge
end WP.V5.GenuineChildCut.FourCusp

end

/-! Unit sum of the four-cusp normalized gap over the three central
curves and all finite outward words on the three branches. -/

section
open scoped ENNReal

namespace WP.V5.GenuineChildCut.FourCusp

/-- The three adjacent positive half-traces at a central triangle. -/
structure ReducedTriple where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 2 < x
  hy : 2 < y
  hz : 2 < z
  markoff : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z
  x_reduced : 2 * x ≤ y * z
  y_reduced : 2 * y ≤ z * x
  z_reduced : 2 * z ≤ x * y

/-- Addresses distinguish the three initial curves, and the first,
second and third sectors of successive exchanges. -/
abbrev Address := Fin 3 ⊕ (List Bool ⊕ (List Bool ⊕ List Bool))

namespace ReducedTriple

variable (t : ReducedTriple)

/-- Every initial half-trace exceeds this same number or equals it. -/
def lower : ℝ := min t.x (min t.y t.z)

theorem lower_gt : 2 < t.lower := lt_min t.hx (lt_min t.hy t.hz)

private theorem lx : t.lower ≤ t.x := min_le_left _ _

private theorem ly : t.lower ≤ t.y := (min_le_right _ _).trans (min_le_left _ _)

private theorem lz : t.lower ≤ t.z := (min_le_right _ _).trans (min_le_right _ _)

def first : TraceEdge t.lower :=
  ⟨t.x, t.y, t.z, t.lower_gt, t.lx, t.ly, t.lz, t.markoff, t.x_reduced⟩

def second : TraceEdge t.lower :=
  ⟨t.y, t.z, t.x, t.lower_gt, t.ly, t.lz, t.lx,
    by linear_combination t.markoff, t.y_reduced⟩

def third : TraceEdge t.lower :=
  ⟨t.z, t.x, t.y, t.lower_gt, t.lz, t.lx, t.ly,
    by linear_combination t.markoff, t.z_reduced⟩

private theorem split :
    t.first.weight + t.second.weight + t.third.weight = 1 := by
  have hx := zero_lt_two.trans t.hx
  have hy := zero_lt_two.trans t.hy
  have hz := zero_lt_two.trans t.hz
  change t.x / (t.y * t.z) + t.y / (t.z * t.x) + t.z / (t.x * t.y) = 1
  field_simp
  nlinarith [t.markoff]

private def central (i : Fin 3) : ℝ :=
  if i = 0 then t.x else if i = 1 then t.y else t.z

/-- The positive half-trace read at an actual address in the Vieta tree. -/
def traceAt : Address → ℝ :=
  Sum.elim t.central
    (Sum.elim (fun w => (TraceEdge.follow w t.first).across)
      (Sum.elim (fun w => (TraceEdge.follow w t.second).across)
        (fun w => (TraceEdge.follow w t.third).across)))

theorem traceAt_gt (a : Address) : 2 < t.traceAt a := by
  have h (e : TraceEdge t.lower) : 2 < e.across := e.size_gt.trans e.size_lt_across
  rcases a with i | w | w | w
  · change 2 < t.central i
    unfold central
    split
    · exact t.hx
    split
    · exact t.hy
    · exact t.hz
  · exact h (TraceEdge.follow w t.first)
  · exact h (TraceEdge.follow w t.second)
  · exact h (TraceEdge.follow w t.third)

/-- The normalized cusp gaps have exact total one on the full positive
trace tree. There is no additional term at the infinite ends of the tree. -/
theorem gap_hasSum : HasSum (fun a : Address => 2 * halfGap (t.traceAt a)) 1 := by
  have hcenter : HasSum (fun i => 2 * halfGap (t.central i))
      (2 * (halfGap t.x + halfGap t.y + halfGap t.z)) := by
    have h := hasSum_fintype (fun i => 2 * halfGap (t.central i))
    rw [Fin.sum_univ_three] at h
    simpa [central, mul_add] using h
  have hE : 1 =
      2 * (halfGap t.x + halfGap t.y + halfGap t.z) +
        ((t.first.weight - (halfGap t.y + halfGap t.z)) +
          ((t.second.weight - (halfGap t.z + halfGap t.x)) +
            (t.third.weight - (halfGap t.x + halfGap t.y)))) := by
    linarith [t.split]
  rw [hE]
  refine HasSum.sum hcenter (HasSum.sum ?_ (HasSum.sum ?_ ?_))
  · exact t.first.wordGap_hasSum
  · exact t.second.wordGap_hasSum
  · exact t.third.wordGap_hasSum

theorem gap_tsum_ennreal :
    (∑' a : Address, ENNReal.ofReal (2 * halfGap (t.traceAt a))) = 1 := by
  have hn (a : Address) : 0 ≤ 2 * halfGap (t.traceAt a) :=
    (mul_pos zero_lt_two (halfGap_facts (t.traceAt_gt a)).1).le
  rw [← ENNReal.ofReal_tsum_of_nonneg hn t.gap_hasSum.summable, t.gap_hasSum.tsum_eq,
    ENNReal.ofReal_one]

end ReducedTriple
end WP.V5.GenuineChildCut.FourCusp

end

/-! Every positive parabolic Fricke triple has a reduced triangle after
finitely many cyclic permutations and Vieta exchanges. Quantitative
descent uses an elementary bound from the Markoff relation. -/

section
open Filter
open scoped Topology

namespace WP.V5.GenuineChildCut.FourCusp

/-- The half-traces before choosing the central triangle. -/
structure TraceTriple where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 2 < x
  hy : 2 < y
  hz : 2 < z
  markoff : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z

namespace TraceTriple

variable (t : TraceTriple)

def size : ℝ := max t.x (max t.y t.z)

theorem size_gt : 2 < t.size := t.hx.trans_le (le_max_left _ _)

def rotate : TraceTriple :=
  ⟨t.y, t.z, t.x, t.hy, t.hz, t.hx, by linear_combination t.markoff⟩

theorem rotate_size : t.rotate.size = t.size := by
  change max t.y (max t.z t.x) = max t.x (max t.y t.z)
  rw [← max_assoc, max_comm]

private theorem exchange_product :
    (t.x - 2) * (t.y * t.z - t.x - 2) = (t.y - t.z) ^ 2 + 4 := by
  linear_combination -t.markoff

theorem exchange_gt : 2 < t.y * t.z - t.x := by
  have h : 0 < (t.x - 2) * (t.y * t.z - t.x - 2) := by
    rw [t.exchange_product]
    positivity
  exact sub_pos.mp (pos_of_mul_pos_right h (sub_nonneg.mpr t.hx.le))

def exchange : TraceTriple :=
  ⟨t.y * t.z - t.x, t.y, t.z, t.exchange_gt, t.hy, t.hz,
    by linear_combination t.markoff⟩

/-- The only operations allowed when choosing a central triangle. -/
def Step (u : TraceTriple) : Prop := u = t.rotate ∨ u = t.exchange

abbrev Moves := Relation.ReflTransGen Step

def Reduced : Prop :=
  2 * t.x ≤ t.y * t.z ∧ 2 * t.y ≤ t.z * t.x ∧ 2 * t.z ≤ t.x * t.y

private theorem high_eq_size (x y z : ℝ) (hy : 2 < y) (hz : 2 < z)
    (h : y * z < 2 * x) : max x (max y z) = x := by
  apply max_eq_left
  apply max_le
  · nlinarith [mul_pos (zero_lt_two.trans hy) (sub_pos.mpr hz)]
  · nlinarith [mul_pos (zero_lt_two.trans hz) (sub_pos.mpr hy)]

private theorem exists_rotation (h : ¬ t.Reduced) :
    ∃ u, Moves t u ∧ u.size = t.size ∧ u.y * u.z < 2 * u.x := by
  by_cases h₁ : 2 * t.x ≤ t.y * t.z
  · by_cases h₂ : 2 * t.y ≤ t.z * t.x
    · have h₃ : t.x * t.y < 2 * t.z := lt_of_not_ge (fun hh => h ⟨h₁, h₂, hh⟩)
      have hR : Moves t t.rotate := Relation.ReflTransGen.single (Or.inl rfl)
      exact ⟨t.rotate.rotate, hR.tail (Or.inl rfl),
        t.rotate.rotate_size.trans t.rotate_size, h₃⟩
    · exact ⟨t.rotate, Relation.ReflTransGen.single (Or.inl rfl), t.rotate_size, lt_of_not_ge h₂⟩
  · exact ⟨t, Relation.ReflTransGen.refl, rfl, lt_of_not_ge h₁⟩

private def lower (M : ℝ) : ℝ := 2 + 4 / M ^ 2

private theorem lower_gt {M : ℝ} (hM : 2 < M) : 2 < lower M := by
  have h := zero_lt_two.trans hM
  exact lt_add_of_pos_right _ (by positivity)

/-- A bounded family of positive Markoff triples stays uniformly away
from the value two in each coordinate. -/
private theorem lower_le {M : ℝ} (hbound : t.size ≤ M) : lower M ≤ t.x := by
  have hm := zero_lt_two.trans (t.size_gt.trans_le hbound)
  have hy : t.y ≤ M := (le_max_left t.y t.z).trans ((le_max_right _ _).trans hbound)
  have hz : t.z ≤ M := (le_max_right t.y t.z).trans ((le_max_right _ _).trans hbound)
  have hprod : t.y * t.z ≤ M ^ 2 := by
    rw [sq]
    exact mul_le_mul hy hz (zero_lt_two.trans t.hz).le hm.le
  have hupper : t.y * t.z - t.x - 2 ≤ M ^ 2 := by linarith [t.hx]
  have hh := mul_le_mul_of_nonneg_left hupper (sub_nonneg.mpr t.hx.le)
  rw [t.exchange_product] at hh
  have hd : 4 / M ^ 2 ≤ t.x - 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [sq_nonneg (t.y - t.z)])
  unfold lower
  linarith

private theorem child_shrink {M : ℝ} (hbound : t.size ≤ M) (hx : t.y * t.z < 2 * t.x)
    (hn : ¬ t.exchange.Reduced) : t.exchange.size ≤ 2 / lower M * t.size := by
  have hlo := lower_gt (t.size_gt.trans_le hbound)
  have hy : lower M ≤ t.y := t.rotate.lower_le (t.rotate_size.trans_le hbound)
  have hz : lower M ≤ t.z :=
    t.rotate.rotate.lower_le ((t.rotate.rotate_size.trans t.rotate_size).trans_le hbound)
  have hM := zero_lt_two.trans hlo
  have h₁ : t.y ≤ 2 / lower M * t.size := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hM]
    exact (mul_le_mul_of_nonneg_left hz (zero_lt_two.trans t.hy).le).trans
      (hx.le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two))
  have h₂ : t.z ≤ 2 / lower M * t.size := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hM, mul_comm t.z]
    exact (mul_le_mul_of_nonneg_right hy (zero_lt_two.trans t.hz).le).trans
      (hx.le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two))
  have ha : 2 * t.exchange.x ≤ t.exchange.y * t.exchange.z := by
    change 2 * (t.y * t.z - t.x) ≤ t.y * t.z
    linarith
  by_cases hb : 2 * t.exchange.y ≤ t.exchange.z * t.exchange.x
  · have hc : t.exchange.x * t.exchange.y < 2 * t.exchange.z :=
      lt_of_not_ge (fun h => hn ⟨ha, hb, h⟩)
    rw [← t.exchange.rotate_size, ← t.exchange.rotate.rotate_size]
    exact (high_eq_size _ _ _ t.exchange.hx t.exchange.hy hc).trans_le h₂
  · rw [← t.exchange.rotate_size]
    exact (high_eq_size _ _ _ t.exchange.hz t.exchange.hx (lt_of_not_ge hb)).trans_le h₁

/-- No independent discreteness assumption on a spectrum is needed to
reach a central triangle. -/
theorem exists_reduced : ∃ u, Moves t u ∧ u.Reduced := by
  by_contra! hnone
  let q := 2 / lower t.size
  have h₀ := lower_gt t.size_gt
  have hq : 0 < q := div_pos zero_lt_two (zero_lt_two.trans h₀)
  have hq' : q < 1 := (div_lt_one (zero_lt_two.trans h₀)).mpr h₀
  have hstep (n : ℕ) : ∃ u, Moves t u ∧ u.size ≤ q ^ n * t.size := by
    induction n with
    | zero => exact ⟨t, Relation.ReflTransGen.refl, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu, hsu⟩ := ih
      obtain ⟨v, hv, hsize, hx⟩ := u.exists_rotation (hnone u hu)
      have hh : Moves t v.exchange := (hu.trans hv).tail (Or.inr rfl)
      have hb : v.size ≤ t.size := hsize.trans_le (hsu.trans
        (mul_le_of_le_one_left (zero_lt_two.trans t.size_gt).le
          (pow_le_one₀ hq.le hq'.le)))
      refine ⟨v.exchange, hh, (v.child_shrink hb hx (hnone _ hh)).trans ?_⟩
      rw [hsize, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hsu hq.le
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const t.size
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by simp : 0 * t.size < 2))).exists
  obtain ⟨u, _, hu⟩ := hstep n
  exact (not_lt_of_ge hu) (hn.trans u.size_gt)

def toReduced (h : t.Reduced) : ReducedTriple :=
  ⟨t.x, t.y, t.z, t.hx, t.hy, t.hz, t.markoff, h.1, h.2.1, h.2.2⟩

end TraceTriple
end WP.V5.GenuineChildCut.FourCusp

end

/-! The four-parabolic Fricke identity and the opposite diagonal
exchange, evaluated on actual real special-linear matrices. The
determinants are retained through the trace products. -/

section

open Matrix
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut.FourCusp

private theorem triple_trace_sum (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    trace (A * B * C) + trace (A * C * B) =
      trace A * trace (B * C) + trace B * trace (A * C) + trace C * trace (A * B) -
        trace A * trace B * trace C := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

set_option maxHeartbeats 800000 in
-- The homogeneous determinantal relation has twelve independent real entries.
private theorem triple_trace_product (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    trace (A * B * C) * trace (A * C * B) =
      trace (A * B) * trace (B * C) * trace (A * C) +
      trace A ^ 2 * B.det * C.det + trace B ^ 2 * A.det * C.det +
      trace C ^ 2 * A.det * B.det +
      trace (A * B) ^ 2 * C.det + trace (B * C) ^ 2 * A.det + trace (A * C) ^ 2 * B.det -
      (trace A * trace B * trace (A * B) * C.det +
       trace B * trace C * trace (B * C) * A.det +
       trace A * trace C * trace (A * C) * B.det) -
      4 * A.det * B.det * C.det := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  ring

private theorem opposite_diagonals (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    B.det * trace (A * C) + trace (A * B * C * B.adjugate) +
        trace (A * B) * trace (B * C) =
      B.det * trace A * trace C + trace B * trace (A * B * C) := by
  rw [adjugate_fin_two]
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  ring

/-- Signed length coordinate of a separating product in the lift
in which the three peripheral factors have positive trace two. -/
def separatingTrace (A B : SL(2, ℝ)) : ℝ := -trace (A.val * B.val)

/-- The companion trace across the ordered pair AB, BC. -/
def otherSeparatingTrace (A B C : SL(2, ℝ)) : ℝ :=
  -trace (A.val * B.val * C.val * (B⁻¹).val)

variable (A B C : SL(2, ℝ))
  (hA : trace A.val = 2) (hB : trace B.val = 2) (hC : trace C.val = 2)
  (hD : trace (A.val * B.val * C.val) = 2)

include hA hB hC hD in
/-- Fricke equation without a chosen ordering of the numerical lengths. -/
theorem four_parabolic_fricke :
    fricke (separatingTrace A B) (separatingTrace B C) (separatingTrace A C) = 0 := by
  have hs := triple_trace_sum A.val B.val C.val
  have hp := triple_trace_product A.val B.val C.val
  rw [hA, hB, hC, hD] at hs
  rw [A.property, B.property, C.property, hA, hB, hC, hD] at hp
  unfold fricke separatingTrace
  linear_combination 2 * hs - hp

include hA hB hC hD in
/-- This additive exchange remains valid where the two diagonal
traces agree, because it uses the actual opposite deck word. -/
theorem four_parabolic_exchange :
    separatingTrace A C + otherSeparatingTrace A B C =
      separatingTrace A B * separatingTrace B C - 8 := by
  have h := opposite_diagonals A.val B.val C.val
  rw [B.property, hA, hB, hC, hD] at h
  unfold separatingTrace otherSeparatingTrace
  change -trace (A.val * C.val) + -trace (A.val * B.val * C.val * B.val.adjugate) = _
  linear_combination -h

end WP.V5.GenuineChildCut.FourCusp

end

end
