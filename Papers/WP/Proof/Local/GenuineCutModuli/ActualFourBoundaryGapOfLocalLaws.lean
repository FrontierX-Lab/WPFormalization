import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.WP.Proof.Local.GenuineCutModuli.ActualFourBoundaryEdgeEstimate
import Papers.WP.Proof.Local.GenuineCutModuli.ActualFourCuspFrickeTreeSum
import Papers.WP.Proof.Local.GenuineCutModuli.ActualFourCuspTraceNetworkEnumeration
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Trigonometric

/-! Matrix trace laws at mixed boundary lengths. In the product order
A, B, C, D the three partners of A are B, D, C for the separating
products AB, BC, AC respectively. -/

noncomputable section
set_option autoImplicit false

open Matrix
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut.FourBoundary

open WP.V5.GenuineChildCut.FourCusp (separatingTrace otherSeparatingTrace)

set_option maxHeartbeats 1200000 in
-- Expand the Fricke identity in the twelve independent entries before
-- applying any of the special-linear determinant equations.
private theorem homogeneous_boundary_fricke (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    trace (A * B * C) ^ 2 -
      trace (A * B * C) * (trace A * trace (B * C) + trace B * trace (A * C) +
        trace C * trace (A * B) - trace A * trace B * trace C) +
      trace (A * B) * trace (B * C) * trace (A * C) +
      trace A ^ 2 * B.det * C.det + trace B ^ 2 * A.det * C.det +
      trace C ^ 2 * A.det * B.det +
      trace (A * B) ^ 2 * C.det + trace (B * C) ^ 2 * A.det + trace (A * C) ^ 2 * B.det -
      (trace A * trace B * trace (A * B) * C.det +
       trace B * trace C * trace (B * C) * A.det +
       trace A * trace C * trace (A * C) * B.det) -
      4 * A.det * B.det * C.det = 0 := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  ring

/-- The actual Fricke equation, allowing arbitrary peripheral lengths. -/
theorem matrix_boundary_fricke (A B C : SL(2, ℝ)) :
    fricke (trace A.val) (trace B.val) (trace (A * B * C).val) (trace C.val)
      (separatingTrace A B) (separatingTrace B C) (separatingTrace A C) = 0 := by
  have h := homogeneous_boundary_fricke A.val B.val C.val
  rw [A.property, B.property, C.property] at h
  unfold fricke separatingTrace
  rw [show (A * B * C).val = A.val * B.val * C.val from rfl]
  linear_combination h

/-- The trace of ABCB⁻¹ is the other root, including at a repeated root. -/
theorem matrix_boundary_exchange (A B C : SL(2, ℝ)) :
    otherSeparatingTrace A B C =
      exchange (trace A.val) (trace B.val) (trace (A * B * C).val) (trace C.val)
        (separatingTrace A B) (separatingTrace B C) (separatingTrace A C) := by
  have h : B.val.det * trace (A.val * C.val) + trace (A.val * B.val * C.val * B.val.adjugate) +
      trace (A.val * B.val) * trace (B.val * C.val) =
      B.val.det * trace A.val * trace C.val + trace B.val * trace (A.val * B.val * C.val) := by
    rw [adjugate_fin_two, det_fin_two]
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [B.property] at h
  unfold exchange separatingTrace otherSeparatingTrace
  change -trace (A.val * B.val * C.val * B.val.adjugate) =
    -trace (A.val * B.val) * -trace (B.val * C.val) -
      trace A.val * trace C.val - trace B.val * trace (A.val * B.val * C.val) -
        -trace (A.val * C.val)
  linear_combination -h

end WP.V5.GenuineChildCut.FourBoundary

end

/-! Move the length-dependent edge flux across the fixed geometric
enumeration from a single cusp surface. The new minimizing face may
differ from the face that indexes the original unbased geometric labels. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology ENNReal

namespace WP.V5.GenuineChildCut.FourCusp

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ} {m : ℝ}

/-- All identities are local to a triangle or its two continuations.
The index function f for the original enumeration is independent of the
positive boundary trace function used here. -/
structure BoundaryFlux (N : V → V → Prop) where
  tr : V → ℝ
  half : V → ℝ
  edge : V → V → V → ℝ
  C : ℝ
  C_nonneg : 0 ≤ C
  tr_pos : ∀ x, 0 < tr x
  half_nonneg : ∀ x, 0 ≤ half x
  edge_nonneg : ∀ {a b c}, Triangle N a b c → 0 ≤ edge a b c
  reverse : ∀ {a b c}, Triangle N a b c → edge a b c = edge a c b
  triangle : ∀ {a b c}, Triangle N a b c →
    edge a b c + edge b c a + edge c a b = 1
  complement : ∀ {a b c d}, Triangle N a b c → Triangle N d b c → a ≠ d →
    edge a b c + edge d b c = 1
  outward : ∀ {a b c d}, Triangle N a b c → Triangle N d b c → a ≠ d →
    tr a ≤ tr d → max (tr b) (tr c) + 1 ≤ tr d
  error : ∀ {a b c d}, Triangle N a b c → Triangle N d b c → a ≠ d →
    tr a ≤ tr d → |edge a b c - (half b + half c)| ≤
      C / max (tr b) (tr c) * edge a b c

namespace BoundaryFlux

variable (W : BoundaryFlux N) (G : TraceNetwork N f) (e : LabeledEdge N f m)

def size : ℝ := max (W.tr e.y) (W.tr e.z)

def weight : ℝ := W.edge e.x e.y e.z

def forward : Prop := W.tr e.x ≤ W.tr (e.introduced G)

theorem weight_nonneg : 0 ≤ W.weight e := W.edge_nonneg e.face

theorem size_pos : 0 < W.size e := (W.tr_pos _).trans_le (le_max_left _ _)

theorem split :
    W.weight (e.next G false) + W.weight (e.next G true) = W.weight e := by
  have hc := W.complement e.face (e.introduced_face G) (G.flip_ne e.face).symm
  have ht := W.triangle (e.introduced_face G)
  have hr := W.reverse (TraceNetwork.rotate (TraceNetwork.rotate (e.introduced_face G)))
  change W.edge e.y e.z (e.introduced G) + W.edge e.z e.y (e.introduced G) = W.edge e.x e.y e.z
  linarith only [hc, ht, hr]

theorem grows (h : W.forward G e) : W.size e + 1 ≤ W.tr (e.introduced G) :=
  W.outward e.face (e.introduced_face G) (G.flip_ne e.face).symm h

theorem falls (h : ¬ W.forward G e) : W.size e + 1 ≤ W.tr e.x :=
  W.outward (e.introduced_face G) e.face (G.flip_ne e.face) (le_of_not_ge h)

theorem child_size (h : W.forward G e) (s : Bool) :
    W.size e + 1 ≤ W.size (e.next G s) := by
  have hg := W.grows G e h
  rw [← e.next_z G s] at hg
  exact hg.trans (le_max_right _ _)

theorem child_old (s : Bool) : W.tr (e.next G s).x ≤ W.size e := by
  cases s
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem child_forward (h : W.forward G e) (s : Bool) : W.forward G (e.next G s) := by
  by_contra h'
  have hl := W.falls G (e.next G s) h'
  linarith only [hl, W.child_size G e h s, W.child_old G e s]

/-- The mass on the two boundary labels of each edge at depth n. -/
def sumAt : ℕ → LabeledEdge N f m → ℝ
  | 0, e => W.half e.y + W.half e.z
  | n + 1, e => sumAt n (e.next G false) + sumAt n (e.next G true)

theorem forward_error (h : W.forward G e) (n : ℕ) :
    |W.weight e - W.sumAt G n e| ≤ W.C / (W.size e + n) * W.weight e := by
  induction n generalizing e with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact W.error e.face (e.introduced_face G) (G.flip_ne e.face).symm h
  | succ n ih =>
    have hstep (b : Bool) :
        |W.weight (e.next G b) - W.sumAt G n (e.next G b)| ≤
          W.C / (W.size e + ↑(n + 1 : ℕ)) * W.weight (e.next G b) := by
      have hle : W.size e + ↑(n + 1 : ℕ) ≤ W.size (e.next G b) + n := by
        rw [Nat.cast_succ]
        linarith only [W.child_size G e h b]
      have h₀ := W.size_pos e
      exact (ih _ (W.child_forward G e h b)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left W.C_nonneg
          (by positivity) hle) (W.weight_nonneg _))
    rw [← W.split G e, sumAt, mul_add]
    have hs := add_le_add (hstep false) (hstep true)
    refine le_trans ?_ hs
    rw [add_sub_add_comm]
    exact abs_add_le _ _

theorem forward_tendsto (h : W.forward G e) :
    Tendsto (fun n => W.sumAt G n e) atTop (𝓝 (W.weight e)) := by
  have hd : Tendsto (fun n : ℕ => W.size e + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => W.C / (W.size e + n) * W.weight e) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := W.C)).div_atTop hd).mul_const (W.weight e)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm, Real.dist_eq]; exact W.forward_error G e h n) ht

/-- The finitely many initially inward steps are removed by descent
in the genuine boundary trace of the old opposite vertex. -/
theorem sumAt_tendsto :
    Tendsto (fun n => W.sumAt G n e) atTop (𝓝 (W.weight e)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (W.tr e.x)
  induction k generalizing e with
  | zero =>
    rw [Nat.cast_zero] at hk
    exact ((W.tr_pos _).not_ge hk.le).elim
  | succ k ih =>
    by_cases h : W.forward G e
    · exact W.forward_tendsto G e h
    rw [Nat.cast_succ] at hk
    have h₁ (s : Bool) : W.tr (e.next G s).x < k := by
      linarith only [W.child_old G e s, W.falls G e h, hk]
    apply (tendsto_add_atTop_iff_nat 1).mp
    rw [← W.split G e]
    exact (ih _ (h₁ false)).add (ih _ (h₁ true))

end BoundaryFlux
end WP.V5.GenuineChildCut.FourCusp

end

/-! Weighted summation over the geometric labels from a single
reference trace atlas, at all values of the boundary parameters. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology ENNReal

namespace WP.V5.GenuineChildCut.FourCusp.BoundaryFlux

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

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ} {m : ℝ}
variable (W : BoundaryFlux N) (G : TraceNetwork N f) (e : LabeledEdge N f m)

def wordGap (w : List Bool) : ℝ := 2 * W.half ((LabeledEdge.walk G w e).introduced G)

theorem sumAt_eq (n : ℕ) : W.sumAt G n e =
    W.half e.y + W.half e.z + ∑ w ∈ balls n, W.wordGap G e w := by
  induction n generalizing e with
  | zero => simp [balls, sumAt]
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
    rw [sumAt, ih, ih, balls, Finset.sum_insert hn, Finset.sum_union hd,
      Finset.sum_map, Finset.sum_map]
    change W.half e.z + W.half (e.introduced G) +
      (∑ w ∈ balls n, W.wordGap G (e.next G false) w) +
      (W.half e.y + W.half (e.introduced G) +
        ∑ w ∈ balls n, W.wordGap G (e.next G true) w) =
      W.half e.y + W.half e.z + (2 * W.half (e.introduced G) +
        ((∑ w ∈ balls n, W.wordGap G (e.next G false) w) +
          ∑ w ∈ balls n, W.wordGap G (e.next G true) w))
    ring

theorem wordGap_hasSum :
    HasSum (W.wordGap G e) (W.weight e - (W.half e.y + W.half e.z)) := by
  have hn : 0 ≤ W.wordGap G e := fun _ => mul_nonneg zero_le_two (W.half_nonneg _)
  have ht : Tendsto (fun n => ∑ w ∈ balls n, W.wordGap G e w) atTop
      (𝓝 (W.weight e - (W.half e.y + W.half e.z))) := by
    simpa only [W.sumAt_eq G e, add_sub_cancel_left] using
      (W.sumAt_tendsto G e).sub_const (W.half e.y + W.half e.z)
  have hb : Summable (W.wordGap G e) := by
    let M := W.weight e - (W.half e.y + W.half e.z) + 1
    have hM : W.weight e - (W.half e.y + W.half e.z) < M := lt_add_one _
    refine summable_of_sum_le hn (c := M) fun u => ?_
    obtain ⟨n, hu, hh⟩ := ((balls_tendsto.eventually (eventually_ge_atTop u)).and
      (ht.eventually (gt_mem_nhds hM))).exists
    exact (Finset.sum_mono_set_of_nonneg hn hu).trans hh.le
  have hf : Tendsto (fun n => ∑ w ∈ balls n, W.wordGap G e w) atTop
      (𝓝 (∑' w, W.wordGap G e w)) := hb.hasSum.comp balls_tendsto
  rw [← tendsto_nhds_unique hf ht]
  exact hb.hasSum

include G in
/-- Every positive boundary decoration on this fixed trace graph gives
unit total normalized gap, indexed by the original geometric labels. -/
theorem gap_hasSum (F : CentralFace N f) :
    HasSum (fun v : V => 2 * W.half v) 1 := by
  apply (F.enumeration G).hasSum_iff.mp
  have h₀ : HasSum (fun i : Fin 3 => 2 * W.half (F.center i))
      (2 * (W.half F.a + W.half F.b + W.half F.c)) := by
    have hi := hasSum_fintype (fun i : Fin 3 => 2 * W.half (F.center i))
    rw [Fin.sum_univ_three] at hi
    simpa [CentralFace.center, CentralFace.start, mul_add] using hi
  have h₁ : W.weight (F.start 0) + W.weight (F.start 1) + W.weight (F.start 2) = 1 :=
    W.triangle F.face
  have hE : 1 =
      2 * (W.half F.a + W.half F.b + W.half F.c) +
        ((W.weight (F.start 0) - (W.half F.b + W.half F.c)) +
          ((W.weight (F.start 1) - (W.half F.c + W.half F.a)) +
            (W.weight (F.start 2) - (W.half F.a + W.half F.b)))) := by linarith
  rw [hE]
  exact HasSum.sum h₀ (HasSum.sum (W.wordGap_hasSum G (F.start 0))
    (HasSum.sum (W.wordGap_hasSum G (F.start 1)) (W.wordGap_hasSum G (F.start 2))))

include G in
theorem gap_tsum_ennreal {a b c : V} (ht : Triangle N a b c) :
    (∑' v, ENNReal.ofReal (2 * W.half v)) = 1 := by
  obtain ⟨x, y, z, t, hxyz, hx, hy, hz⟩ := G.triangle_reduction ht
  have hf := W.gap_hasSum G (⟨x, y, z, t, hxyz, hx, hy, hz⟩ : CentralFace N f)
  have hn (v : V) : 0 ≤ 2 * W.half v := mul_nonneg zero_le_two (W.half_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hf.summable, hf.tsum_eq, ENNReal.ofReal_one]

end WP.V5.GenuineChildCut.FourCusp.BoundaryFlux

end

/-! The original labeled network has a uniform trace gap for every
positive decoration with local outward growth. No lower bound on the
systole of a family of surfaces is required. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.FourCusp

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ}
variable {m : ℝ} (G : TraceNetwork N f) (u : V → ℝ)
variable (hlarge : ∀ x, 2 < u x)
variable (hg : ∀ {a b c d}, Triangle N a b c → Triangle N d b c → a ≠ d →
  u a ≤ u d → max (u b) (u c) + 1 ≤ u d)

include hg in
private theorem word_lower_forward (e : LabeledEdge N f m)
    (h : u e.x ≤ u (e.introduced G)) (w : List Bool) :
    max (u e.y) (u e.z) ≤ u ((LabeledEdge.walk G w e).introduced G) := by
  induction w generalizing e with
  | nil =>
    have he := hg e.face (e.introduced_face G) (G.flip_ne e.face).symm h
    change max (u e.y) (u e.z) ≤ u (e.introduced G)
    linarith
  | cons a w ih =>
    have he := hg e.face (e.introduced_face G) (G.flip_ne e.face).symm h
    have hx : u (e.next G a).x ≤ max (u e.y) (u e.z) := by
      cases a
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hret : u (e.introduced G) ≤ max (u (e.next G a).y) (u (e.next G a).z) := by
      rw [e.next_z]
      exact le_max_right _ _
    have hf : u (e.next G a).x ≤ u ((e.next G a).introduced G) := by
      by_contra! hne
      have hm := hg ((e.next G a).introduced_face G) (e.next G a).face
        (G.flip_ne (e.next G a).face) hne.le
      linarith only [he, hx, hret, hm]
    exact (show max (u e.y) (u e.z) ≤ u (e.introduced G) by linarith only [he]).trans
      (hret.trans (ih (e.next G a) hf))

include hg hlarge in
private theorem exists_sector_lower_bound (e : LabeledEdge N f m) :
    ∃ q : ℝ, 2 < q ∧ ∀ w, q ≤ u ((LabeledEdge.walk G w e).introduced G) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (u e.x)
  induction n generalizing e with
  | zero =>
    rw [Nat.cast_zero] at hn
    have := hlarge e.x
    linarith
  | succ n ih =>
    by_cases h : u e.x ≤ u (e.introduced G)
    · exact ⟨max (u e.y) (u e.z), (hlarge _).trans_le (le_max_left _ _),
        word_lower_forward G u hg e h⟩
    have he := hg (e.introduced_face G) e.face (G.flip_ne e.face) (le_of_not_ge h)
    rw [Nat.cast_succ] at hn
    have hl : u (e.next G false).x < n := by
      change u e.y < n
      linarith only [he, hn, le_max_left (u e.y) (u e.z)]
    have hr : u (e.next G true).x < n := by
      change u e.z < n
      linarith only [he, hn, le_max_right (u e.y) (u e.z)]
    obtain ⟨l, h₁, hL⟩ := ih _ hl
    obtain ⟨r, h₂, hR⟩ := ih _ hr
    refine ⟨min (u (e.introduced G)) (min l r), lt_min (hlarge _) (lt_min h₁ h₂), ?_⟩
    rintro (_ | ⟨b, w⟩)
    · exact min_le_left _ _
    · cases b
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (hL w))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (hR w))

include G hg hlarge in
/-- Uniform lower trace at all actual labels. Only one finite center
and descent before the first outward step enter the proof. -/
theorem exists_labeled_uniform_trace_bound {a b c : V} (h : Triangle N a b c) :
    ∃ q : ℝ, 2 < q ∧ ∀ v, q ≤ u v := by
  obtain ⟨x, y, z, t, ht, hx, hy, hz⟩ := G.triangle_reduction h
  let F : CentralFace N f := ⟨x, y, z, t, ht, hx, hy, hz⟩
  choose r hr hu using fun i => exists_sector_lower_bound G u hlarge hg (F.start i)
  let m₀ := fun i => min (u (F.center i)) (r i)
  have hm₀ (i : Fin 3) : 2 < m₀ i := lt_min (hlarge _) (hr i)
  let q := min (m₀ 0) (min (m₀ 1) (m₀ 2))
  have hq (i : Fin 3) : q ≤ m₀ i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨q, lt_min (hm₀ _) (lt_min (hm₀ _) (hm₀ _)), fun v => ?_⟩
  rcases F.seen_all G v with ⟨i, rfl⟩ | ⟨i, w, rfl⟩
  · exact (hq i).trans (min_le_left _ _)
  · exact (hq i).trans ((min_le_right _ _).trans (hu i w))

end WP.V5.GenuineChildCut.FourCusp

end

/-! On a four-ended sphere with a distinguished cusp, shifting each
positive internal trace by its partner's peripheral trace makes the
outward exchange and the splitting of the gap masses explicit. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.FourCusp

/-- Fricke polynomial for the peripheral traces 2, b, c, d. -/
def cuspBoundaryFricke (b c d x y z : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 + z ^ 2 - x * y * z + (2 * b + c * d) * x +
    (2 * c + b * d) * y + (2 * d + b * c) * z + b ^ 2 + c ^ 2 + d ^ 2 + 2 * b * c * d

/-- The same polynomial in X = x + b, Y = y + c, Z = z + d. -/
def shiftedFricke (b c d X Y Z : ℝ) : ℝ :=
  X ^ 2 + Y ^ 2 + Z ^ 2 + d * X * Y + c * X * Z + b * Y * Z - X * Y * Z

theorem cusp_boundary_fricke_shift (b c d x y z : ℝ) :
    cuspBoundaryFricke b c d x y z = shiftedFricke b c d (x + b) (y + c) (z + d) := by
  unfold cuspBoundaryFricke shiftedFricke
  ring

def shiftedAcross (c d X Y Z : ℝ) : ℝ := Y * Z - d * Y - c * Z - X

theorem shiftedAcross_read (b c d x y z : ℝ) :
    shiftedAcross c d (x + b) (y + c) (z + d) = (y * z - (2 * b + c * d) - x) + b := by
  unfold shiftedAcross
  ring

theorem shiftedFricke_across (b c d X Y Z : ℝ) :
    shiftedFricke b c d (shiftedAcross c d X Y Z) Y Z = shiftedFricke b c d X Y Z := by
  unfold shiftedAcross shiftedFricke
  ring

theorem shiftedFricke_product {b c d X Y Z : ℝ} (h : shiftedFricke b c d X Y Z = 0) :
    X * shiftedAcross c d X Y Z = Y ^ 2 + Z ^ 2 + b * Y * Z := by
  unfold shiftedFricke at h
  unfold shiftedAcross
  linear_combination -h

/-- Either of the two larger roots in a tie grows by at least the
smaller retained trace. This gives linear escape on every forward sector. -/
theorem shiftedAcross_grows {b c d X Y Z : ℝ}
    (h : shiftedFricke b c d X Y Z = 0) (hb : 2 ≤ b)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) (hout : X ≤ shiftedAcross c d X Y Z) :
    Y + Z ≤ shiftedAcross c d X Y Z := by
  have hp := shiftedFricke_product h
  have hn := mul_le_mul_of_nonneg_right hb (mul_pos hy hz).le
  have hsq := mul_le_mul_of_nonneg_right hout (hx.trans_le hout).le
  nlinarith

/-- Fraction of the outgoing boundary carried by the edge opposite X. -/
def shiftedFlux (c d X Y Z : ℝ) : ℝ :=
  X / (Y * Z) + c / (2 * Y) + d / (2 * Z)

theorem shiftedFlux_complement (c d X Y Z : ℝ) (hy : 0 < Y) (hz : 0 < Z) :
    shiftedFlux c d X Y Z + shiftedFlux c d (shiftedAcross c d X Y Z) Y Z = 1 := by
  unfold shiftedFlux shiftedAcross
  field_simp
  ring

theorem shiftedFlux_triangle {b c d X Y Z : ℝ} (h : shiftedFricke b c d X Y Z = 0)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) :
    shiftedFlux c d X Y Z + shiftedFlux d b Y Z X + shiftedFlux b c Z X Y = 1 := by
  unfold shiftedFricke at h
  unfold shiftedFlux
  field_simp
  linear_combination 2 * h

theorem shiftedFlux_split {b c d X Y Z : ℝ} (h : shiftedFricke b c d X Y Z = 0)
    (hx' : 0 < shiftedAcross c d X Y Z) (hy : 0 < Y) (hz : 0 < Z) :
    shiftedFlux d b Y Z (shiftedAcross c d X Y Z) +
      shiftedFlux b c Z (shiftedAcross c d X Y Z) Y = shiftedFlux c d X Y Z := by
  have h' := shiftedFlux_triangle ((shiftedFricke_across b c d X Y Z).trans h) hx' hy hz
  linarith only [h', shiftedFlux_complement c d X Y Z hy hz]

/-- Half of the normalized cusp gap in the shifted trace coordinate. -/
def shiftedHalfGap (k V : ℝ) : ℝ :=
  (1 - Real.sqrt ((V - k) ^ 2 - 4) / V) / 2

theorem shiftedHalfGap_bounds {k V : ℝ} (hk : 2 ≤ k) (hv : k + 2 < V) :
    0 < shiftedHalfGap k V ∧ shiftedHalfGap k V ≤ (k + 2) / (2 * V) ∧
      shiftedHalfGap k V ≤ k / V := by
  have hV : 0 < V := by linarith
  have hq : 0 < (V - k) ^ 2 - 4 := by nlinarith
  have hr := Real.sqrt_nonneg ((V - k) ^ 2 - 4)
  have hs := Real.sq_sqrt hq.le
  have hi : V - k - 2 ≤ Real.sqrt ((V - k) ^ 2 - 4) := by nlinarith
  have hu : Real.sqrt ((V - k) ^ 2 - 4) < V := by
    have hprod := mul_pos (show 0 < k by linarith) (show 0 < 2 * V - k by linarith)
    nlinarith
  unfold shiftedHalfGap
  refine ⟨div_pos (sub_pos.mpr ((div_lt_one hV).2 hu)) zero_lt_two, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

theorem shiftedHalfGap_quadratic {k V : ℝ} (hV : 0 < V) (hv : k + 2 < V) :
    shiftedHalfGap k V * (1 - shiftedHalfGap k V) =
      k / (2 * V) + (4 - k ^ 2) / (4 * V ^ 2) := by
  have hs := Real.sq_sqrt (show 0 ≤ (V - k) ^ 2 - 4 by nlinarith)
  unfold shiftedHalfGap
  field_simp
  linear_combination -4 * hs

/-- The boundary correction is exactly one mixed inverse product.
Its sign is unrestricted. -/
theorem shiftedFlux_quadratic {b c d X Y Z : ℝ} (h : shiftedFricke b c d X Y Z = 0)
    (hy : 0 < Y) (hz : 0 < Z) (hy' : c + 2 < Y) (hz' : d + 2 < Z) :
    shiftedFlux c d X Y Z * (1 - shiftedFlux c d X Y Z) =
      shiftedHalfGap c Y * (1 - shiftedHalfGap c Y) +
      shiftedHalfGap d Z * (1 - shiftedHalfGap d Z) + (b - c * d / 2) / (Y * Z) := by
  rw [shiftedHalfGap_quadratic hy hy', shiftedHalfGap_quadratic hz hz']
  unfold shiftedFricke at h
  unfold shiftedFlux
  field_simp
  linear_combination -16 * h

end WP.V5.GenuineChildCut.FourCusp

end

/-! Uniform relative error of the finite frontier gap sum on the positive
four-ended character variety when the first peripheral is parabolic. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.FourCusp

private theorem weighted_gap_error {u v p q w D δ z : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : p ≤ 1 / 2 - δ) (hq' : q ≤ 1 / 2 - δ)
    (hpD : p ≤ D * u) (hqD : q ≤ D * v)
    (hδ : 0 < δ) (hD : 1 ≤ D) (hz : |z| ≤ D ^ 2)
    (hw : u + v ≤ w) (hhalf : w ≤ 1 / 2) (hpq : p + q ≤ 2 * w)
    (h : w * (1 - w) = p * (1 - p) + q * (1 - q) + z * (u * v)) :
    |w - (p + q)| ≤ 6 * D ^ 2 / δ * min u v * w := by
  have hw₀ := (add_pos hu hv).trans_le hw
  have hD₀ := zero_lt_one.trans_le hD
  have huvw : u * v ≤ min u v * w := by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hu.le).trans hw) hu.le
    · rw [min_eq_right hvu, mul_comm u v]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hv.le).trans hw) hv.le
  by_cases hlarge : δ ≤ 2 * D * min u v
  · have hδD : 1 ≤ 6 * D ^ 2 / δ * min u v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
      have ht : 2 * D ≤ 6 * D ^ 2 := by nlinarith
      exact hlarge.trans (mul_le_mul_of_nonneg_right ht (lt_min hu hv).le)
    exact (show |w - (p + q)| ≤ w from abs_le.mpr ⟨by linarith, by linarith⟩).trans
      (le_mul_of_one_le_left hw₀.le hδD)
  have hsmall : p + q ≤ 1 / 2 - δ + D * min u v := by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv]
      linarith
    · rw [min_eq_right hvu]
      linarith
  have hwδ : δ / 2 ≤ 1 - w - (p + q) := by linarith
  have hpos := (half_pos hδ).trans_le hwδ
  have hc : (w - (p + q)) * (1 - w - (p + q)) = 2 * (p * q) + z * (u * v) := by
    linear_combination h
  have hpqD : p * q ≤ D ^ 2 * (u * v) := by
    calc
      _ ≤ D * u * (D * v) := mul_le_mul hpD hqD hq (mul_pos hD₀ hu).le
      _ = _ := by ring
  have hErr : |w - (p + q)| * (δ / 2) ≤ 3 * D ^ 2 * (min u v * w) := by
    calc
      _ ≤ |w - (p + q)| * (1 - w - (p + q)) :=
        mul_le_mul_of_nonneg_left hwδ (abs_nonneg _)
      _ = |2 * (p * q) + z * (u * v)| := by
        rw [← abs_of_pos hpos, ← abs_mul, hc]
      _ ≤ |2 * (p * q)| + |z * (u * v)| := abs_add_le _ _
      _ ≤ 3 * D ^ 2 * (u * v) := by
        rw [abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg hp hq)), abs_mul,
          abs_of_pos (mul_pos hu hv)]
        linarith only [hpqD, mul_le_mul_of_nonneg_right hz (mul_pos hu hv).le]
      _ ≤ _ := mul_le_mul_of_nonneg_left huvw (by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith only [hErr]

/-- Relative flux error with the same three boundary labels throughout
the two daughters of a directed edge. -/
theorem shiftedFlux_error {b c d X Y Z D δ : ℝ} (h : shiftedFricke b c d X Y Z = 0)
    (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hbu : b ≤ D) (hcu : c ≤ D) (hdu : d ≤ D)
    (hx : 0 < X) (hy : c + 2 < Y) (hz : d + 2 < Z)
    (hδ : 0 < δ) (hyδ : (c + 2) / (2 * Y) ≤ 1 / 2 - δ)
    (hzδ : (d + 2) / (2 * Z) ≤ 1 / 2 - δ)
    (hout : X ≤ shiftedAcross c d X Y Z) :
    |shiftedFlux c d X Y Z - (shiftedHalfGap c Y + shiftedHalfGap d Z)| ≤
      6 * D ^ 2 / δ / max Y Z * shiftedFlux c d X Y Z := by
  have hY : 0 < Y := by linarith
  have hZ : 0 < Z := by linarith
  have hD : 1 ≤ D := by linarith
  have hc₀ : 0 ≤ c := by linarith
  have hd₀ : 0 ≤ d := by linarith
  have hD₀ : 0 ≤ D := by linarith
  have hb' : |b - c * d / 2| ≤ D ^ 2 := by
    have hcd := mul_le_mul hcu hdu hd₀ hD₀
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hY' := shiftedHalfGap_bounds hc hy
  have hZ' := shiftedHalfGap_bounds hd hz
  have hmin : 1 / max Y Z = min (1 / Y) (1 / Z) := by
    rcases le_total Y Z with hYZ | hZY
    · rw [max_eq_right hYZ, min_eq_right (one_div_le_one_div_of_le hY hYZ)]
    · rw [max_eq_left hZY, min_eq_left (one_div_le_one_div_of_le hZ hZY)]
  have hr : shiftedFlux c d X Y Z ≤ 1 / 2 := by
    have he := shiftedFlux_complement c d X Y Z hY hZ
    have hle := div_le_div_of_nonneg_right hout (mul_pos hY hZ).le
    unfold shiftedFlux at he ⊢
    linarith
  have hs : c / Y + d / Z ≤ 2 * shiftedFlux c d X Y Z := by
    unfold shiftedFlux
    have hX := div_pos hx (mul_pos hY hZ)
    rw [show c / (2 * Y) = c / Y / 2 by ring,
      show d / (2 * Z) = d / Z / 2 by ring]
    linarith
  rw [show 6 * D ^ 2 / δ / max Y Z =
    6 * D ^ 2 / δ * min (1 / Y) (1 / Z) by rw [← hmin]; ring]
  refine weighted_gap_error (one_div_pos.mpr hY) (one_div_pos.mpr hZ) hY'.1.le hZ'.1.le
    (hY'.2.1.trans hyδ) (hZ'.2.1.trans hzδ) ?_ ?_ hδ hD hb' ?_ hr
    ((add_le_add hY'.2.2 hZ'.2.2).trans hs) ?_
  · rw [mul_one_div]
    exact hY'.2.2.trans (div_le_div_of_nonneg_right hcu hY.le)
  · rw [mul_one_div]
    exact hZ'.2.2.trans (div_le_div_of_nonneg_right hdu hZ.le)
  · have h₁ := div_le_div_of_nonneg_right hc hY.le
    have h₂ := div_le_div_of_nonneg_right hd hZ.le
    rw [show 2 / Y = 2 * (1 / Y) by ring] at h₁
    rw [show 2 / Z = 2 * (1 / Z) by ring] at h₂
    linarith
  · rw [shiftedFlux_quadratic h hY hZ hy hz]
    ring

end WP.V5.GenuineChildCut.FourCusp

end

/-! Read shifted endpoint masses on the original physical length scale. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.FourCusp

def physicalCuspTrace (l : ℝ) : ℝ := 2 * Real.cosh (l / 2)

theorem physicalCuspTrace_eq (l : ℝ) :
    physicalCuspTrace l = Real.exp (l / 2) + (Real.exp (l / 2))⁻¹ := by
  rw [physicalCuspTrace, Real.cosh_eq, Real.exp_neg]
  ring

theorem two_le_physicalCuspTrace (l : ℝ) : 2 ≤ physicalCuspTrace l := by
  rw [physicalCuspTrace_eq]
  have ht := Real.exp_pos (l / 2)
  apply (mul_le_mul_iff_left₀ ht).mp
  rw [add_mul, inv_mul_cancel₀ ht.ne']
  nlinarith [sq_nonneg (Real.exp (l / 2) - 1)]

theorem two_lt_physicalCuspTrace {l : ℝ} (hl : 0 < l) : 2 < physicalCuspTrace l := by
  rw [physicalCuspTrace_eq]
  let t := Real.exp (l / 2)
  have ht : 1 < t := Real.one_lt_exp_iff.mpr (half_pos hl)
  have ht' : 0 < t := zero_lt_one.trans ht
  change 2 < t + t⁻¹
  apply (mul_lt_mul_iff_left₀ ht').mp
  rw [add_mul, inv_mul_cancel₀ ht'.ne']
  nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]

private theorem shiftedHalfGap_exp {t p : ℝ} (ht : 1 < t) (hp : 0 < p) :
    2 * shiftedHalfGap (p + p⁻¹) (t + t⁻¹ + (p + p⁻¹)) =
      (1 + t / p)⁻¹ + (1 + t * p)⁻¹ := by
  have ht₀ := zero_lt_one.trans ht
  have ht₁ : t⁻¹ < t := (inv_lt_one_of_one_lt₀ ht).trans ht
  have hs : (t + t⁻¹) ^ 2 - 4 = (t - t⁻¹) ^ 2 := by
    field_simp
    ring
  have hpos : 0 < t + t⁻¹ + (p + p⁻¹) := by positivity
  unfold shiftedHalfGap
  rw [add_sub_cancel_right, hs, Real.sqrt_sq (sub_nonneg.mpr ht₁.le)]
  field_simp
  ring

/-- The two directed contributions at an endpoint sum to the two
literal normalized cusp-gap terms for partner length y and waist length l. -/
theorem shiftedHalfGap_length (y : ℝ) {l : ℝ} (hl : 0 < l) :
    2 * shiftedHalfGap (physicalCuspTrace y) (physicalCuspTrace l + physicalCuspTrace y) =
      (1 + Real.exp ((l - y) / 2))⁻¹ + (1 + Real.exp ((l + y) / 2))⁻¹ := by
  rw [physicalCuspTrace_eq, physicalCuspTrace_eq, sub_div, add_div, Real.exp_sub, Real.exp_add]
  exact shiftedHalfGap_exp (Real.one_lt_exp_iff.mpr (half_pos hl)) (Real.exp_pos (y / 2))

end WP.V5.GenuineChildCut.FourCusp

end

/-! The geodesic-base decoration is a genuine boundary flux on the
fixed labeled network. All estimates depend on the spectrum of one
surface and its four fixed peripheral lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.GenuineChildCut.FourBoundary

open WP.V5.GenuineChildCut.FourCusp (Triangle TraceNetwork BoundaryFlux
  exists_labeled_uniform_trace_bound)

private theorem endpoint_positive {r b t : ℝ} (hr : 1 < r) (hb : 2 ≤ b) (ht : 1 < t) :
    0 < endpoint r b t := by
  have hr₀ := zero_lt_one.trans hr
  have ht₀ := zero_lt_one.trans ht
  have hb₀ := zero_lt_two.trans_le hb
  have hden : 0 < b + t / r + r / t := by positivity
  have hnum : 0 < b + r * t + (r * t)⁻¹ := by positivity
  have h₁ : 0 < r ^ 2 - 1 := by nlinarith
  have h₂ : 0 < r ^ 4 - 1 := by nlinarith [sq_pos_of_pos h₁]
  have hgap : 0 < r ^ 2 * (b + t / r + r / t) - (b + r * t + (r * t)⁻¹) := by
    rw [show r ^ 2 * (b + t / r + r / t) - (b + r * t + (r * t)⁻¹) =
      (r ^ 2 - 1) * b + (r ^ 4 - 1) / (r * t) by field_simp; ring]
    positivity
  have hlog := Real.log_lt_log (div_pos hnum hden) ((div_lt_iff₀ hden).mpr (sub_pos.mp hgap))
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith only [hlog, endpoint_log_ratio hr₀ hb₀ ht₀]

theorem edge_reverse (r b c d x y z : ℝ) :
    edge r b c d x y z = edge r c b d y x z := by
  unfold edge Q
  rw [mul_comm (x + r * b) (y + r * c),
    add_comm (Real.log (lengthProduct _ b x)) (Real.log (lengthProduct _ c y))]

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ}

/-- The supplied triangle equations refer to the genuine labeled
peripheral traces of this particular geometric marking. -/
structure LengthDecoration (N : V → V → Prop) where
  r : ℝ
  base : 1 < r
  peripheral : Fin 3 → ℝ
  label : V → Fin 3
  boundary : ∀ i, 2 ≤ peripheral i
  radial : V → ℝ
  positive : ∀ v, 1 < radial v
  law : ∀ {z x y}, Triangle N z x y →
    fricke (tr r) (peripheral (label x)) (peripheral (label y)) (peripheral (label z))
      (tr (radial x)) (tr (radial y)) (tr (radial z)) = 0
  next : ∀ {z x y w}, Triangle N z x y → Triangle N w x y → z ≠ w →
    label w = label z ∧ tr (radial w) =
      exchange (tr r) (peripheral (label x)) (peripheral (label y)) (peripheral (label z))
        (tr (radial x)) (tr (radial y)) (tr (radial z))

namespace LengthDecoration

variable (D : LengthDecoration N) (G : TraceNetwork N f)

def u (x : V) : ℝ := tr (D.radial x)

def b (x : V) : ℝ := D.peripheral (D.label x)

def mass (z x y : V) : ℝ :=
  edge D.r (D.b x) (D.b y) (D.b z) (D.u x) (D.u y) (D.u z)

theorem u_gt (x : V) : 2 < D.u x := by
  have ht := D.positive x
  have ht₀ := zero_lt_one.trans ht
  apply (mul_lt_mul_iff_left₀ ht₀).mp
  rw [u, tr, add_mul, inv_mul_cancel₀ ht₀.ne']
  nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]

theorem b_ge (x : V) : 2 ≤ D.b x := D.boundary _

theorem tr_base : 2 ≤ tr D.r := two_le_trace (zero_lt_one.trans D.base)

theorem outward {z x y w : V} (h : Triangle N z x y) (h' : Triangle N w x y)
    (hne : z ≠ w) (hle : D.u z ≤ D.u w) :
    max (D.u x) (D.u y) + 1 ≤ D.u w := by
  have he : D.u w =
      exchange (tr D.r) (D.b x) (D.b y) (D.b z) (D.u x) (D.u y) (D.u z) :=
    (D.next h h' hne).2
  rw [he] at hle ⊢
  have hg := exchange_growth D.tr_base (D.b_ge x) (D.b_ge y) (D.b_ge z)
    (D.u_gt x) (D.u_gt y) (D.u_gt z) (D.law h) hle
  linarith

include G in
theorem exists_discriminant_margin {a b c : V} (h : Triangle N a b c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v, δ * D.u v ≤ D.radial v - (D.radial v)⁻¹ := by
  obtain ⟨m, hm, hmin⟩ := exists_labeled_uniform_trace_bound G D.u D.u_gt D.outward h
  have hm₀ := zero_lt_two.trans hm
  refine ⟨1 - 2 / m, sub_pos.mpr ((div_lt_one hm₀).mpr hm), fun v => ?_⟩
  have hle := mul_le_mul_of_nonneg_left (hmin v) (div_nonneg zero_le_two hm₀.le)
  rw [div_mul_cancel₀ _ hm₀.ne'] at hle
  have hv : D.u v = D.radial v + (D.radial v)⁻¹ := rfl
  have hd := inv_lt_one_of_one_lt₀ (D.positive v)
  linarith only [hle, hv, hd]

include G in
theorem bounded_mass_error {a b c : V} (h₀ : Triangle N a b c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z x y w}, Triangle N z x y → Triangle N w x y → z ≠ w →
      D.u z ≤ D.u w →
      |D.mass z x y - (endpoint D.r (D.b x) (D.radial x) +
          endpoint D.r (D.b y) (D.radial y))| ≤
        C / max (D.u x) (D.u y) * D.mass z x y := by
  obtain ⟨δ, hδ, hmargin⟩ := D.exists_discriminant_margin G h₀
  let cap (j : Fin 3 × Fin 3 × Fin 3) :=
    relativeCap D.r (D.peripheral j.1) (D.peripheral j.2.1) (D.peripheral j.2.2) δ
  obtain ⟨C, hC⟩ := (finite_range cap).bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z x y w h h' hne hout
  have he : D.u w =
      exchange (tr D.r) (D.b x) (D.b y) (D.b z) (D.u x) (D.u y) (D.u z) :=
    (D.next h h' hne).2
  rw [he] at hout
  have hbound := edge_relative_estimate D.base (D.b_ge x) (D.b_ge y) (D.b_ge z)
    (D.positive x) (D.positive y) (D.u_gt z) (D.law h) hout hδ (hmargin x) (hmargin y)
  have hp := edge_pos D.base (D.b_ge x) (D.b_ge y) (D.b_ge z)
    (D.u_gt x) (D.u_gt y) (D.u_gt z) (D.law h)
  have hc : relativeCap D.r (D.b x) (D.b y) (D.b z) δ ≤ max C 0 :=
    (hC (mem_range_self (D.label x, D.label y, D.label z))).trans (le_max_left _ _)
  have hs := (zero_lt_two.trans (D.u_gt x)).trans_le (le_max_left (D.u x) (D.u y))
  exact hbound.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hs.le) hp.le)


include G in
/-- The logarithmic edge observable is a normalized flux on the very same
geometric labels used to enumerate the cusp trace network. -/
theorem exists_boundary_flux {a b c : V} (h₀ : Triangle N a b c) :
    ∃ W : BoundaryFlux N, ∀ v, W.half v =
      endpoint D.r (D.b v) (D.radial v) / (2 * Real.log D.r) := by
  obtain ⟨C, hC, herror⟩ := D.bounded_mass_error G h₀
  let L := 2 * Real.log D.r
  have hL : 0 < L := mul_pos zero_lt_two (Real.log_pos D.base)
  refine ⟨{
    tr := D.u
    half := fun v => endpoint D.r (D.b v) (D.radial v) / L
    edge := fun z x y => D.mass z x y / L
    C := C
    C_nonneg := hC
    tr_pos := fun v => zero_lt_two.trans (D.u_gt v)
    half_nonneg := fun v =>
      (div_pos (endpoint_positive D.base (D.b_ge v) (D.positive v)) hL).le
    edge_nonneg := ?_
    reverse := ?_
    triangle := ?_
    complement := ?_
    outward := D.outward
    error := ?_ }, fun _ => rfl⟩
  · intro z x y hz
    exact (div_pos (edge_pos D.base (D.b_ge x) (D.b_ge y) (D.b_ge z)
      (D.u_gt x) (D.u_gt y) (D.u_gt z) (D.law hz)) hL).le
  · intro z x y _
    exact congrArg (fun m : ℝ => m / L) (edge_reverse D.r (D.b x) (D.b y) (D.b z)
      (D.u x) (D.u y) (D.u z))
  · intro z x y hz
    have he : D.mass z x y + D.mass x y z + D.mass y z x = L :=
      edge_triangle D.base (D.b_ge x) (D.b_ge y) (D.b_ge z)
        (D.u_gt x) (D.u_gt y) (D.u_gt z) (D.law hz)
    rw [← add_div, ← add_div, he, div_self hL.ne']
  · intro z x y w h h' hne
    have hl : D.b w = D.b z := congrArg D.peripheral (D.next h h' hne).1
    have ht : D.u w =
        exchange (tr D.r) (D.b x) (D.b y) (D.b z) (D.u x) (D.u y) (D.u z) :=
      (D.next h h' hne).2
    rw [← add_div]
    apply (div_eq_one_iff_eq hL.ne').2
    unfold mass
    rw [hl, ht]
    exact edge_complement D.base (D.b_ge x) (D.b_ge y) (D.b_ge z)
      (D.u_gt x) (D.u_gt y) (D.u_gt z) (D.law h)
  · intro z x y w h h' hne hout
    rw [← add_div, ← sub_div, abs_div, abs_of_pos hL, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (herror h h' hne hout) hL.le

include G in
/-- The full weighted sum over the geometric labels at a geodesic base
has total one. Boundary lengths enter through the parabolic or hyperbolic
partner trace at each of the three labels. -/
theorem geometric_gap_tsum {a b c : V} (h₀ : Triangle N a b c) :
    (∑' v, ENNReal.ofReal
      (2 * endpoint D.r (D.b v) (D.radial v) / (2 * Real.log D.r))) = 1 := by
  obtain ⟨W, he⟩ := D.exists_boundary_flux G h₀
  simpa only [he, mul_div_assoc] using W.gap_tsum_ennreal G h₀

end LengthDecoration
end WP.V5.GenuineChildCut.FourBoundary

end

/-! The parabolic-base member of the boundary flux family. The additive
flux uses shifted traces. The same unshifted physical traces control its
outward growth and the eventual relative error. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.GenuineChildCut.FourBoundary

open WP.V5.GenuineChildCut.FourCusp

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ}

/-- Local equations at a distinguished cusp in the original labelled
four-ended spectrum. -/
structure CuspDecoration (N : V → V → Prop) where
  peripheral : Fin 3 → ℝ
  label : V → Fin 3
  boundary : ∀ i, 2 ≤ peripheral i
  u : V → ℝ
  positive : ∀ v, 2 < u v
  law : ∀ {z x y}, Triangle N z x y →
    fricke 2 (peripheral (label x)) (peripheral (label y)) (peripheral (label z))
      (u x) (u y) (u z) = 0
  next : ∀ {z x y w}, Triangle N z x y → Triangle N w x y → z ≠ w →
    label w = label z ∧ u w =
      exchange 2 (peripheral (label x)) (peripheral (label y)) (peripheral (label z))
        (u x) (u y) (u z)

namespace CuspDecoration

variable (D : CuspDecoration N) (G : TraceNetwork N f)

def b (x : V) : ℝ := D.peripheral (D.label x)

def shifted (x : V) : ℝ := D.u x + D.b x

def mass (z x y : V) : ℝ :=
  shiftedFlux (D.b x) (D.b y) (D.shifted z) (D.shifted x) (D.shifted y)

theorem b_ge (x : V) : 2 ≤ D.b x := D.boundary _

theorem shifted_large (x : V) : D.b x + 2 < D.shifted x := by
  unfold shifted
  linarith [D.positive x]

theorem shifted_pos (x : V) : 0 < D.shifted x := by
  linarith [D.b_ge x, D.shifted_large x]

theorem shifted_law {z x y : V} (h : Triangle N z x y) :
    shiftedFricke (D.b z) (D.b x) (D.b y) (D.shifted z) (D.shifted x) (D.shifted y) = 0 := by
  unfold shifted
  rw [← cusp_boundary_fricke_shift]
  have he : fricke 2 (D.b x) (D.b y) (D.b z) (D.u x) (D.u y) (D.u z) = 0 := D.law h
  unfold fricke at he
  unfold cuspBoundaryFricke
  linear_combination he

theorem shifted_next {z x y w : V} (h : Triangle N z x y) (h' : Triangle N w x y)
    (hne : z ≠ w) : D.shifted w =
      shiftedAcross (D.b x) (D.b y) (D.shifted z) (D.shifted x) (D.shifted y) := by
  have hl : D.b w = D.b z := congrArg D.peripheral (D.next h h' hne).1
  have he : D.u w = exchange 2 (D.b x) (D.b y) (D.b z) (D.u x) (D.u y) (D.u z) :=
    (D.next h h' hne).2
  unfold shifted
  rw [shiftedAcross_read, hl, he]
  unfold exchange
  ring

theorem outward {z x y w : V} (h : Triangle N z x y) (h' : Triangle N w x y)
    (hne : z ≠ w) (hle : D.u z ≤ D.u w) :
    max (D.u x) (D.u y) + 1 ≤ D.u w := by
  have he : D.u w = exchange 2 (D.b x) (D.b y) (D.b z) (D.u x) (D.u y) (D.u z) :=
    (D.next h h' hne).2
  rw [he] at hle ⊢
  have hg := exchange_growth le_rfl (D.b_ge x) (D.b_ge y) (D.b_ge z)
    (D.positive x) (D.positive y) (D.positive z) (D.law h) hle
  linarith

include G in
theorem exists_boundary_flux {a b c : V} (h₀ : Triangle N a b c) :
    ∃ W : BoundaryFlux N, ∀ v, W.half v = shiftedHalfGap (D.b v) (D.shifted v) := by
  obtain ⟨U, hU⟩ := (finite_range D.peripheral).bddAbove
  have hcap (v : V) : D.b v ≤ U := hU (mem_range_self _)
  obtain ⟨m, hm, hmin⟩ := exists_labeled_uniform_trace_bound G D.u D.positive D.outward h₀
  let δ := (m - 2) / (2 * (m + U))
  have hU₀ : 0 < U := (zero_lt_two.trans_le (D.b_ge a)).trans_le (hcap a)
  have hm₀ := zero_lt_two.trans hm
  have hδ : 0 < δ := div_pos (sub_pos.mpr hm) (by positivity)
  have hδu (x : V) : (D.b x + 2) / (2 * D.shifted x) ≤ 1 / 2 - δ := by
    have hx := D.shifted_pos x
    unfold δ
    field_simp
    unfold shifted
    have h₁ := mul_nonneg (sub_nonneg.mpr (hmin x)) (add_pos zero_lt_two hU₀).le
    have h₂ := mul_nonneg (sub_pos.mpr hm).le (sub_nonneg.mpr (hcap x))
    linarith only [h₁, h₂]
  have hm₁ (z x y : V) : 0 ≤ D.mass z x y := by
    have hz := D.shifted_pos z
    have hx := D.shifted_pos x
    have hy := D.shifted_pos y
    have hq := zero_lt_two.trans_le (D.b_ge x)
    have hp := zero_lt_two.trans_le (D.b_ge y)
    unfold mass shiftedFlux
    positivity
  refine ⟨{
    tr := D.u
    half := fun v => shiftedHalfGap (D.b v) (D.shifted v)
    edge := D.mass
    C := 6 * U ^ 2 / δ
    C_nonneg := by positivity
    tr_pos := fun v => zero_lt_two.trans (D.positive v)
    half_nonneg := fun v => (shiftedHalfGap_bounds (D.b_ge v) (D.shifted_large v)).1.le
    edge_nonneg := fun _ => hm₁ _ _ _
    reverse := ?_
    triangle := ?_
    complement := ?_
    outward := D.outward
    error := ?_ }, fun _ => rfl⟩
  · intro z x y _
    unfold mass shiftedFlux
    ring
  · intro z x y h
    exact shiftedFlux_triangle (D.shifted_law h) (D.shifted_pos z)
      (D.shifted_pos x) (D.shifted_pos y)
  · intro z x y w h h' hne
    unfold mass
    rw [D.shifted_next h h' hne]
    exact shiftedFlux_complement _ _ _ _ _ (D.shifted_pos x) (D.shifted_pos y)
  · intro z x y w h h' hne hout
    have hg : D.shifted z ≤ D.shifted w := by
      have he : D.b w = D.b z := congrArg D.peripheral (D.next h h' hne).1
      unfold shifted
      rw [he]
      exact add_le_add_left hout _
    rw [D.shifted_next h h' hne] at hg
    have herr := shiftedFlux_error (D.shifted_law h) (D.b_ge z) (D.b_ge x) (D.b_ge y)
      (hcap z) (hcap x) (hcap y) (D.shifted_pos z) (D.shifted_large x) (D.shifted_large y)
      hδ (hδu x) (hδu y) hg
    have hp : 0 < max (D.u x) (D.u y) :=
      (zero_lt_two.trans (D.positive x)).trans_le (le_max_left _ _)
    have he (u : V) : D.u u ≤ D.shifted u :=
      le_add_of_nonneg_right (zero_le_two.trans (D.b_ge u))
    exact herr.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hp (max_le_max (he x) (he y))) (hm₁ _ _ _))

include G in
/-- The cusp formula at arbitrary nonnegative lengths of the three
partners, summed over the original labels. -/
theorem geometric_gap_tsum {a b c : V} (h₀ : Triangle N a b c) :
    (∑' v, ENNReal.ofReal (2 * shiftedHalfGap (D.b v) (D.shifted v))) = 1 := by
  obtain ⟨W, he⟩ := D.exists_boundary_flux G h₀
  simpa only [he] using W.gap_tsum_ennreal G h₀

end CuspDecoration
end WP.V5.GenuineChildCut.FourBoundary

end

/-! The literal normalized gap at all four boundary vectors, in the
single fixed geometric label set. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.FourBoundary

open WP.V5.GenuineChildCut.FourCusp (physicalCuspTrace physicalCuspTrace_eq
  two_le_physicalCuspTrace two_lt_physicalCuspTrace shiftedHalfGap_length Triangle TraceNetwork)

/-- The explicitly normalized two-cuff function, with its limiting
cusp value displayed in the same expression. -/
def directGap (x y z : ℝ) : ℝ :=
  if x = 0 then
    (1 + Real.exp ((z - y) / 2))⁻¹ + (1 + Real.exp ((z + y) / 2))⁻¹
  else
    (x - Real.log ((Real.cosh (y / 2) + Real.cosh ((z + x) / 2)) /
      (Real.cosh (y / 2) + Real.cosh ((z - x) / 2)))) / x

theorem tr_exp (x : ℝ) : tr (Real.exp (x / 2)) = physicalCuspTrace x :=
  (physicalCuspTrace_eq x).symm

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ}

variable (L : Fin 4 → ℝ) (j : V → Fin 3) (l : V → ℝ)

private def b (v : V) : ℝ := physicalCuspTrace (L (j v).succ)

/-- The local length data express precisely the two original Fricke
conditions, with the labels of the opposite diagonals retained. -/
structure PhysicalLaws (N : V → V → Prop) : Prop where
  waist_pos : ∀ v, 0 < l v
  triangle : ∀ {z x y}, Triangle N z x y →
    fricke (physicalCuspTrace (L 0)) (b L j x) (b L j y) (b L j z)
      (physicalCuspTrace (l x)) (physicalCuspTrace (l y)) (physicalCuspTrace (l z)) = 0
  opposite : ∀ {z x y w}, Triangle N z x y → Triangle N w x y → z ≠ w →
    j w = j z ∧ physicalCuspTrace (l w) =
      exchange (physicalCuspTrace (L 0)) (b L j x) (b L j y) (b L j z)
        (physicalCuspTrace (l x)) (physicalCuspTrace (l y)) (physicalCuspTrace (l z))

variable {L j l}

/-- Handle the parabolic base directly, with its actual two logistic gap terms. -/
theorem physical_gap_at_cusp (G : TraceNetwork N f) (D : PhysicalLaws L j l N)
    (hL : L 0 = 0) {a b₀ c : V} (ht : Triangle N a b₀ c) :
    (∑' v, ENNReal.ofReal (directGap (L 0) (L (j v).succ) (l v))) = 1 := by
  have h₀ : physicalCuspTrace (L 0) = 2 := by simp [physicalCuspTrace, hL]
  let d : CuspDecoration N := {
    peripheral := fun i => physicalCuspTrace (L i.succ)
    label := j
    boundary := fun _ => two_le_physicalCuspTrace _
    u := fun v => physicalCuspTrace (l v)
    positive := fun v => two_lt_physicalCuspTrace (D.waist_pos v)
    law := by
      intro z x y h
      simpa only [h₀, b] using D.triangle h
    next := by
      intro z x y w h h' hne
      simpa only [h₀, b] using D.opposite h h' hne }
  refine Eq.trans (tsum_congr fun v => ?_) (d.geometric_gap_tsum G ht)
  apply congrArg ENNReal.ofReal
  rw [directGap, ite_eq_left hL]
  exact (shiftedHalfGap_length (L (j v).succ) (D.waist_pos v)).symm

theorem physical_gap_at_boundary (G : TraceNetwork N f) (D : PhysicalLaws L j l N)
    (hL : 0 < L 0) {a b₀ c : V} (ht : Triangle N a b₀ c) :
    (∑' v, ENNReal.ofReal (directGap (L 0) (L (j v).succ) (l v))) = 1 := by
  let d : LengthDecoration N := {
    r := Real.exp (L 0 / 2)
    base := Real.one_lt_exp_iff.mpr (half_pos hL)
    peripheral := fun i => physicalCuspTrace (L i.succ)
    label := j
    boundary := fun _ => two_le_physicalCuspTrace _
    radial := fun v => Real.exp (l v / 2)
    positive := fun v => Real.one_lt_exp_iff.mpr (half_pos (D.waist_pos v))
    law := by
      intro z x y h
      simpa only [tr_exp, b] using D.triangle h
    next := by
      intro z x y w h h' hne
      simpa only [tr_exp, b] using D.opposite h h' hne }
  refine Eq.trans (tsum_congr fun v => ?_) (d.geometric_gap_tsum G ht)
  apply congrArg ENNReal.ofReal
  rw [directGap, ite_eq_right hL.ne']
  change _ =
    2 * endpoint (Real.exp (L 0 / 2)) (2 * Real.cosh (L (j v).succ / 2))
      (Real.exp (l v / 2)) / (2 * Real.log (Real.exp (L 0 / 2)))
  rw [endpoint_physical_gap, Real.log_exp, show 2 * (L 0 / 2) = L 0 by ring]

/-- One fixed center suffices at every nonnegative boundary length,
including when the first boundary is a cusp. -/
theorem physical_gap_tsum (G : TraceNetwork N f) (D : PhysicalLaws L j l N)
    (hL : 0 ≤ L 0) {a b₀ c : V} (ht : Triangle N a b₀ c) :
    (∑' v, ENNReal.ofReal (directGap (L 0) (L (j v).succ) (l v))) = 1 := by
  rcases hL.eq_or_lt with h | h
  · exact physical_gap_at_cusp G D h.symm ht
  · exact physical_gap_at_boundary G D h ht

end WP.V5.GenuineChildCut.FourBoundary

end
