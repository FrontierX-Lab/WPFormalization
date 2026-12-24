import Papers.WP.Proof.Geometry.FiniteCycleArcCells
import Mathlib.Topology.CWComplex.Classical.Finite

noncomputable section
open Set Metric unitInterval _root_.Topology
open WP.Topology.FiniteCycleArcs
open scoped Topology

namespace WP.Topology.FiniteNativeGraph

/-- Actual finite vertices and actual native arcs, allowing arbitrary endpoint attachments. -/
def graphCell (V J : Type) : ℕ → Type
  | 0 => V
  | 1 => J
  | _ + 2 => PEmpty

variable {X V J : Type} [TopologicalSpace X]
variable (C : Set X) (v : V → X) (A : J → I → X)
variable (hv : Function.Injective v) (hA : ∀ j, Continuous (A j))
variable (hend : ∀ j, A j 0 ∈ range v ∧ A j 1 ∈ range v)
variable (hfib : ∀ (i j : J) (s t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
  A i s = A j t → i = j ∧ s = t)
variable (hno : ∀ j (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → A j t ∉ range v)
variable (hcover : range v ∪ ⋃ j, range (A j) = C)

def nativeEdge (j : J) (x : Fin 1 → ℝ) : X := A j (arcParameter x)

include hA in
theorem continuous_nativeEdge (j : J) : Continuous (nativeEdge A j) :=
  (hA j).comp continuous_arcParameter

omit [TopologicalSpace X] in
@[simp] theorem nativeEdge_affine (j : J) (t : I) :
    nativeEdge A j ![2 * (t : ℝ) - 1] = A j t := by
  simp only [nativeEdge, arcParameter_affine]

omit [TopologicalSpace X] in
include hfib in
theorem nativeEdge_injective_open (j : J) : InjOn (nativeEdge A j) (ball 0 1) := by
  intro x hx y hy he
  have h := hfib j j (arcParameter x) (arcParameter y)
    (arcParameter_open y hy).1 (arcParameter_open y hy).2 he
  exact arcParameter_injective_closed (ball_subset_closedBall hx) (ball_subset_closedBall hy) h.2

variable [T2Space X]

include hA hfib in
/-- Compactness proves the inverse on the open edge, even when the two closed endpoints agree. -/
theorem continuousOn_nativeEdge_inverse (j : J) :
    ContinuousOn ((nativeEdge_injective_open A hfib j).toPartialEquiv
      (nativeEdge A j) (ball 0 1)).symm (nativeEdge A j '' ball 0 1) := by
  let e := (nativeEdge_injective_open A hfib j).toPartialEquiv (nativeEdge A j) (ball 0 1)
  apply PartialEquiv.continuousOn_symm_of_compact e (closedBall 0 1)
    (isCompact_closedBall 0 1) (continuous_nativeEdge A hA j).continuousOn ball_subset_closedBall
  intro x hx ht
  obtain ⟨y, hy, he⟩ := ht
  have h := hfib j j (arcParameter x) (arcParameter y)
    (arcParameter_open y hy).1 (arcParameter_open y hy).2 he.symm
  have hxy := arcParameter_injective_closed hx (ball_subset_closedBall hy) h.2
  exact hxy.symm ▸ hy

omit [TopologicalSpace X] [T2Space X] in
include hfib in
theorem nativeEdges_disjoint (i j : J) (hne : i ≠ j) :
    Disjoint (nativeEdge A i '' ball 0 1) (nativeEdge A j '' ball 0 1) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, _, rfl⟩ ⟨y, hy, he⟩
  exact hne (hfib i j _ _ (arcParameter_open y hy).1 (arcParameter_open y hy).2 he.symm).1

omit [TopologicalSpace X] [T2Space X] in
include hno in
theorem nativeEdge_ne_vertex (j : J) (k : V) (x : Fin 1 → ℝ) (hx : x ∈ ball 0 1) :
    nativeEdge A j x ≠ v k := by
  intro he
  exact hno j _ (arcParameter_open x hx).1 (arcParameter_open x hx).2 ⟨k, he.symm⟩

def nativeCharacteristic : (n : ℕ) → graphCell V J n → PartialEquiv (Fin n → ℝ) X
  | 0, k => PartialEquiv.single ![] (v k)
  | 1, j => (nativeEdge_injective_open A hfib j).toPartialEquiv (nativeEdge A j) (ball 0 1)
  | _ + 2, j => j.elim

variable [Finite V] [Finite J]

/-- A finite native-arc CW on its actual ambient subset. Endpoint loops are allowed. -/
@[instance_reducible]
def finiteNativeGraphCW : CWComplex C := by
  classical
  apply CWComplex.mkFinite C (graphCell V J) (nativeCharacteristic v A hfib)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    change IsEmpty PEmpty
    infer_instance
  · intro n
    rcases n with _ | _ | n <;> dsimp [graphCell] <;> infer_instance
  · intro n k
    rcases n with _ | _ | n
    · ext x
      have hx : x = ![] := Subsingleton.elim _ _
      simp [nativeCharacteristic, PartialEquiv.single, hx]
    · rfl
    · exact k.elim
  · intro n k
    rcases n with _ | _ | n
    · exact continuousOn_const
    · exact (continuous_nativeEdge A hA k).continuousOn
    · exact k.elim
  · intro n k
    rcases n with _ | _ | n
    · exact continuousOn_const
    · exact continuousOn_nativeEdge_inverse A hA hfib k
    · exact k.elim
  · rintro ⟨n, k⟩ _ ⟨l, j⟩ _ hne
    change Disjoint (nativeCharacteristic v A hfib n k '' ball 0 1)
      (nativeCharacteristic v A hfib l j '' ball 0 1)
    rcases n with _ | _ | n <;> rcases l with _ | _ | l
    · apply disjoint_left.mpr
      rintro p ⟨x, _, hx⟩ ⟨y, _, hy⟩
      exact hne (congrArg (Sigma.mk 0) (hv (hx.trans hy.symm)))
    · apply disjoint_left.mpr
      rintro p ⟨x, _, hx⟩ ⟨y, hy, he⟩
      exact nativeEdge_ne_vertex v A hno j k y hy (he.trans hx.symm)
    · exact j.elim
    · apply disjoint_left.mpr
      rintro p ⟨x, hx, he⟩ ⟨y, _, hy⟩
      exact nativeEdge_ne_vertex v A hno k j x hx (he.trans hy.symm)
    · apply nativeEdges_disjoint A hfib
      intro h
      exact hne (congrArg (Sigma.mk 1) h)
    · exact j.elim
    · exact k.elim
    · exact k.elim
    · exact k.elim
  · intro n k x hx
    rcases n with _ | _ | n
    · have hh : dist x 0 = (1 : ℝ) := mem_sphere.mp hx
      rw [Subsingleton.elim x 0, dist_self] at hh
      norm_num at hh
    · have hn : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
      have hc : ‖x‖ = |x 0| := by
        apply le_antisymm
        · apply (pi_norm_le_iff_of_nonneg (abs_nonneg (x 0))).mpr
          intro i
          fin_cases i
          exact le_rfl
        · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0
      have hp : arcParameter x = 0 ∨ arcParameter x = 1 := by
        rw [hc] at hn
        rcases le_total 0 (x 0) with hs | hs
        · right
          apply Subtype.ext
          rw [arcParameter_closed x (sphere_subset_closedBall hx), abs_of_nonneg hs] at *
          change (x 0 + 1) / 2 = 1
          linarith
        · left
          apply Subtype.ext
          rw [arcParameter_closed x (sphere_subset_closedBall hx), abs_of_nonpos hs] at *
          change (x 0 + 1) / 2 = 0
          linarith
      have hvx : nativeEdge A k x ∈ range v := by
        rcases hp with h | h
        · simpa only [nativeEdge, h] using (hend k).1
        · simpa only [nativeEdge, h] using (hend k).2
      obtain ⟨j, hj⟩ := hvx
      exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by decide,
        mem_iUnion.mpr ⟨j, ⟨![], by simp, hj⟩⟩⟩⟩
    · exact k.elim
  · rw [← hcover]
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      obtain ⟨k, hk⟩ := mem_iUnion.mp hn
      obtain ⟨x, hx, rfl⟩ := hk
      rcases n with _ | _ | n
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨k, arcParameter x, rfl⟩)
      · exact k.elim
    · rintro (⟨k, rfl⟩ | hp)
      · exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨k, ⟨![], by simp, rfl⟩⟩⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨j,
          ⟨![2 * (t : ℝ) - 1], affineParameter_closed t, nativeEdge_affine A j t⟩⟩⟩

theorem finiteNativeGraphCW_finite :
    let _ : CWComplex C := finiteNativeGraphCW C v A hv hA hend hfib hno hcover
    RelCWComplex.Finite C := by
  let _ : CWComplex C := finiteNativeGraphCW C v A hv hA hend hfib hno hcover
  refine { eventually_isEmpty_cell := ?_, finite_cell := ?_ }
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    change IsEmpty PEmpty
    infer_instance
  · intro n
    rcases n with _ | _ | n <;> change Finite (graphCell V J _) <;>
      dsimp [graphCell] <;> infer_instance

theorem finiteNativeGraphCW_card :
    Nat.card ((finiteNativeGraphCW C v A hv hA hend hfib hno hcover).cell 0) = Nat.card V ∧
      Nat.card ((finiteNativeGraphCW C v A hv hA hend hfib hno hcover).cell 1) = Nat.card J :=
  ⟨rfl, rfl⟩

theorem finiteNativeGraphCW_native (j : J) (t : I) :
    (finiteNativeGraphCW C v A hv hA hend hfib hno hcover).map 1 j
      ![2 * (t : ℝ) - 1] = A j t := nativeEdge_affine A j t

end WP.Topology.FiniteNativeGraph
