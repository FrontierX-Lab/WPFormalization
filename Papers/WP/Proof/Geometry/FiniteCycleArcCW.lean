import Papers.WP.Proof.Geometry.FiniteCycleArcCells

noncomputable section
open Set Metric unitInterval _root_.Topology
open WP.Geometry.PeriodicIntervalChains
open WP.Topology.FiniteCycleArcs
open scoped Topology

namespace WP.Topology.FiniteCycleArcs

/-- The indices of the actual finite 1-dimensional cell family. -/
def cycleCell (m : ℕ) : ℕ → Type
  | 0 => Fin m
  | 1 => Fin m
  | _ + 2 => PEmpty

variable {X : Type} [TopologicalSpace X] [T2Space X] (m : ℕ) (A : Fin m × I → X)
    (hA : Continuous A) (hsurj : Function.Surjective A)
    (hfib : ∀ a b, A a = A b ↔ cyclicEndpointRel m a b)

def cycleCharacteristic : (n : ℕ) → cycleCell m n → PartialEquiv (Fin n → ℝ) X
  | 0, k => PartialEquiv.single ![] (vertex m A k)
  | 1, k => (edge_injective_open m A hfib k).toPartialEquiv (edge m A k) (ball 0 1)
  | _ + 2, k => k.elim

/-- A continuous finite native-arc family with the exact cyclic endpoint fibers gives
an actual finite classical CW on its actual target. A single edge may be a closed loop. -/
@[instance_reducible]
def finiteCycleCW : CWComplex (univ : Set X) := by
  classical
  apply CWComplex.mkFinite (univ : Set X) (cycleCell m) (cycleCharacteristic m A hfib)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    change IsEmpty PEmpty
    infer_instance
  · intro n
    rcases n with _ | _ | n <;> dsimp [cycleCell] <;> infer_instance
  · intro n k
    rcases n with _ | _ | n
    · ext x
      have hx : x = ![] := Subsingleton.elim _ _
      simp [cycleCharacteristic, PartialEquiv.single, hx]
    · rfl
    · exact k.elim
  · intro n k
    rcases n with _ | _ | n
    · exact continuousOn_const
    · exact (continuous_edge m A hA k).continuousOn
    · exact k.elim
  · intro n k
    rcases n with _ | _ | n
    · exact continuousOn_const
    · exact continuousOn_edge_inverse m A hfib hA k
    · exact k.elim
  · rintro ⟨n, k⟩ _ ⟨l, j⟩ _ hne
    change Disjoint (cycleCharacteristic m A hfib n k '' ball 0 1)
      (cycleCharacteristic m A hfib l j '' ball 0 1)
    rcases n with _ | _ | n <;> rcases l with _ | _ | l
    · apply disjoint_left.mpr
      rintro p ⟨x, _, hx⟩ ⟨y, _, hy⟩
      have he : vertex m A k = vertex m A j := hx.trans hy.symm
      exact hne (congrArg (Sigma.mk 0) (vertex_injective m A hfib he))
    · apply disjoint_left.mpr
      rintro p ⟨x, _, hx⟩ ⟨y, hy, he⟩
      exact edge_ne_vertex m A hfib j k y hy (he.trans hx.symm)
    · exact j.elim
    · apply disjoint_left.mpr
      rintro p ⟨x, hx, he⟩ ⟨y, _, hy⟩
      exact edge_ne_vertex m A hfib k j x hx (he.trans hy.symm)
    · apply edges_disjoint m A hfib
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
          change |x 0| ≤ |x 0|
          exact le_rfl
        · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0
      have hp : arcParameter x = 0 ∨ arcParameter x = 1 := by
        rw [hc] at hn
        rcases le_total 0 (x 0) with hs | hs
        · right
          apply Subtype.ext
          rw [arcParameter_closed x (sphere_subset_closedBall hx)]
          rw [abs_of_nonneg hs] at hn
          change (x 0 + 1) / 2 = 1
          linarith
        · left
          apply Subtype.ext
          rw [arcParameter_closed x (sphere_subset_closedBall hx)]
          rw [abs_of_nonpos hs] at hn
          change (x 0 + 1) / 2 = 0
          linarith
      have hv : edge m A k x = vertex m A k ∨
          edge m A k x = vertex m A (finRotate m k) := by
        rcases hp with h | h
        · exact Or.inl (by simp only [edge, h, vertex])
        · exact Or.inr (by simpa only [edge, h] using endpoint_next m A hfib k)
      rcases hv with h | h
      · exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by decide,
          mem_iUnion.mpr ⟨k, ⟨![], by simp, h.symm⟩⟩⟩⟩
      · exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by decide,
          mem_iUnion.mpr ⟨finRotate m k, ⟨![], by simp, h.symm⟩⟩⟩⟩
    · exact k.elim
  · apply subset_antisymm (subset_univ _)
    intro p _
    obtain ⟨⟨k, t⟩, ht⟩ := hsurj p
    exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨k,
      ⟨![2 * (t : ℝ) - 1], affineParameter_closed t, (edge_affine m A k t).trans ht⟩⟩⟩

/-- Both finite cell counts are exactly the number of original arcs, not Euler/genus. -/
theorem finiteCycleCW_card :
    Nat.card ((finiteCycleCW m A hA hsurj hfib).cell 0) = m ∧
      Nat.card ((finiteCycleCW m A hA hsurj hfib).cell 1) = m := by
  exact ⟨Nat.card_fin m, Nat.card_fin m⟩

theorem finiteCycleCW_finite :
    let _ : CWComplex (univ : Set X) := finiteCycleCW m A hA hsurj hfib
    RelCWComplex.Finite (univ : Set X) := by
  let _ : CWComplex (univ : Set X) := finiteCycleCW m A hA hsurj hfib
  refine { eventually_isEmpty_cell := ?_, finite_cell := ?_ }
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    change IsEmpty PEmpty
    infer_instance
  · intro n
    rcases n with _ | _ | n <;> change Finite (cycleCell m _) <;>
      dsimp [cycleCell] <;> infer_instance

/-- The characteristic map evaluates to the original native arc at every closed parameter. -/
theorem finiteCycleCW_edge (k : Fin m) (t : I) :
    (finiteCycleCW m A hA hsurj hfib).map 1 k ![2 * (t : ℝ) - 1] = A (k, t) :=
  edge_affine m A k t

@[simp] theorem finiteCycleCW_vertex (k : Fin m) :
    (finiteCycleCW m A hA hsurj hfib).map 0 k ![] = A (k, 0) := rfl

end WP.Topology.FiniteCycleArcs
