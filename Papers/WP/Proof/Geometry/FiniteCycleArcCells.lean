import Papers.WP.Proof.Geometry.PeriodicChainCircleFibers
import Papers.WP.Proof.Geometry.CompactRelativeTwoCell
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open Set Metric unitInterval _root_.Topology
open WP.Geometry.PeriodicIntervalChains
open scoped Topology

namespace WP.Topology.FiniteCycleArcs

/-- The standard closed 1-ball parameter, extended continuously by interval projection. -/
def arcParameter (x : Fin 1 → ℝ) : I :=
  projIcc 0 1 (by norm_num) ((x 0 + 1) / 2)

theorem continuous_arcParameter : Continuous arcParameter :=
  continuous_projIcc.comp (by fun_prop)

theorem arcParameter_closed (x : Fin 1 → ℝ) (hx : x ∈ closedBall 0 1) :
    (arcParameter x : ℝ) = (x 0 + 1) / 2 := by
  have hnorm : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hbase : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have hcoord : |x 0| ≤ 1 := hbase.trans hnorm
  have ht : (x 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hcoord
    constructor <;> linarith
  simp only [arcParameter, projIcc_of_mem _ ht]

theorem arcParameter_open (x : Fin 1 → ℝ) (hx : x ∈ ball 0 1) :
    0 < (arcParameter x : ℝ) ∧ (arcParameter x : ℝ) < 1 := by
  have hnorm : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
  have hbase : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have hcoord : |x 0| < 1 := hbase.trans_lt hnorm
  rw [arcParameter_closed x (ball_subset_closedBall hx)]
  obtain ⟨hl, hu⟩ := abs_lt.mp hcoord
  constructor <;> linarith

theorem arcParameter_injective_closed {x y : Fin 1 → ℝ}
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1)
    (he : arcParameter x = arcParameter y) : x = y := by
  have h := congrArg Subtype.val he
  rw [arcParameter_closed x hx, arcParameter_closed y hy] at h
  funext i
  fin_cases i
  change x 0 = y 0
  linarith

theorem affineParameter_closed (t : I) : ![2 * (t : ℝ) - 1] ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i
  change |2 * (t : ℝ) - 1| ≤ 1
  rw [abs_le]
  constructor <;> linarith [t.property.1, t.property.2]

@[simp] theorem arcParameter_affine (t : I) : arcParameter ![2 * (t : ℝ) - 1] = t := by
  apply Subtype.ext
  rw [arcParameter_closed _ (affineParameter_closed t)]
  simp only [Matrix.cons_val_zero]
  ring

variable {X : Type} (m : ℕ) (A : Fin m × I → X)
    (hfib : ∀ a b, A a = A b ↔ cyclicEndpointRel m a b)

def vertex (k : Fin m) : X := A (k, 0)
def edge (k : Fin m) (x : Fin 1 → ℝ) : X := A (k, arcParameter x)

theorem continuous_edge [TopologicalSpace X] (hA : Continuous A) (k : Fin m) :
    Continuous (edge m A k) :=
  hA.comp (continuous_const.prodMk continuous_arcParameter)

include hfib in
/-- Interior points have no other preimages, even among all closed arc parameters. -/
theorem fiber_open_unique {a b : Fin m × I}
    (hb : 0 < (b.2 : ℝ) ∧ (b.2 : ℝ) < 1) (he : A a = A b) : a = b := by
  rcases (hfib a b).mp he with h | ⟨_, h0, _⟩ | ⟨_, h1, _⟩
  · exact h
  · have hh := congrArg Subtype.val h0
    exact (ne_of_gt hb.1 hh).elim
  · have hh := congrArg Subtype.val h1
    exact (ne_of_lt hb.2 hh).elim

include hfib in
theorem vertex_injective : Function.Injective (vertex m A) := by
  intro k l he
  have h01 : (0 : I) ≠ 1 := by intro h; have hh := congrArg Subtype.val h; norm_num at hh
  rcases (hfib (k, 0) (l, 0)).mp he with h | ⟨h, _, _⟩ | ⟨_, h, _⟩
  · exact congrArg Prod.fst h
  · exact (h01 h).elim
  · exact (h01 h).elim

include hfib in
theorem edge_injective_open (k : Fin m) : Set.InjOn (edge m A k) (ball 0 1) := by
  intro x hx y hy he
  have h := fiber_open_unique m A hfib (arcParameter_open y hy) he
  exact arcParameter_injective_closed (ball_subset_closedBall hx) (ball_subset_closedBall hy)
    (congrArg Prod.snd h)

include hfib in
/-- The true end of each edge attaches to the next start, including a self-loop for m=1. -/
theorem endpoint_next (k : Fin m) : A (k, 1) = vertex m A (finRotate m k) :=
  (hfib _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

@[simp] theorem edge_affine (k : Fin m) (t : I) :
    edge m A k ![2 * (t : ℝ) - 1] = A (k, t) := by simp only [edge, arcParameter_affine]

include hfib in
theorem edge_ne_vertex (k l : Fin m) (x : Fin 1 → ℝ) (hx : x ∈ ball 0 1) :
    edge m A k x ≠ vertex m A l := by
  intro he
  have hh := fiber_open_unique m A hfib (arcParameter_open x hx) he.symm
  have ht := congrArg (fun a : Fin m × I => (a.2 : ℝ)) hh
  exact (ne_of_gt (arcParameter_open x hx).1 ht.symm).elim

include hfib in
theorem edges_disjoint (k l : Fin m) (hne : k ≠ l) :
    Disjoint (edge m A k '' ball 0 1) (edge m A l '' ball 0 1) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have h := fiber_open_unique m A hfib (arcParameter_open x hx) he
  exact hne (congrArg Prod.fst h).symm

/-- The compact closed interval gives the actual inverse on the open edge. -/
theorem continuousOn_edge_inverse [TopologicalSpace X] [T2Space X]
    (hA : Continuous A) (k : Fin m) :
    ContinuousOn ((edge_injective_open m A hfib k).toPartialEquiv
      (edge m A k) (ball 0 1)).symm (edge m A k '' ball 0 1) := by
  let e := (edge_injective_open m A hfib k).toPartialEquiv (edge m A k) (ball 0 1)
  apply PartialEquiv.continuousOn_symm_of_compact e (closedBall 0 1)
    (isCompact_closedBall 0 1) (continuous_edge m A hA k).continuousOn ball_subset_closedBall
  intro x hx ht
  change edge m A k x ∈ edge m A k '' ball 0 1 at ht
  obtain ⟨y, hy, he⟩ := ht
  have hp := fiber_open_unique m A hfib (arcParameter_open y hy) he.symm
  have hxy := arcParameter_injective_closed hx (ball_subset_closedBall hy) (congrArg Prod.snd hp)
  exact hxy.symm ▸ hy

end WP.Topology.FiniteCycleArcs
