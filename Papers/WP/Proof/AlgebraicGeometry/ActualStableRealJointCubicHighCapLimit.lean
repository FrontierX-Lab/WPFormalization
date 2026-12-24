import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapGrid

/-! Every independently shrinking compact moment reads the weighted grid, in any axis order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

open JointCap

variable {d m n g : ℕ}

theorem boundary_grid (e : Fin m ↪ Fin n) (k : Fin m → ℕ) (hd : WP.dimension g n + 1 ≤ d) :
    sample d k (grid e (boundaryValue g n)) =
      ∑ r ∈ degreeTuples g n, momentCoefficient r (geometricBracket (cohomologyData g n) r) *
        axisOutside e r * ∏ i, if r (e i) = k i then (-1 : ℝ) ^ k i else 0 := by
  unfold boundaryValue
  simp only [moment_monomial]
  refine sample_grid_sum e k _ _ ?_
  intro r hr i
  rw [mem_degreeTuples_iff] at hr
  exact (Nat.succ_le_succ ((Finset.single_le_sum (f := r)
    (fun j _ => Nat.zero_le (r j)) (Finset.mem_univ i)).trans hr)).trans hd

theorem permute_grid (e : Fin m ↪ Fin n) (k : Fin m → ℕ) (hd : WP.dimension g n + 1 ≤ d)
    (σ : Equiv.Perm (Fin m)) :
    sample d (k ∘ σ) (grid (σ.toEmbedding.trans e) (boundaryValue g n)) =
      sample d k (grid e (boundaryValue g n)) := by
  have he : Set.range (σ.toEmbedding.trans e) = Set.range e := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨σ j,rfl⟩
    rintro ⟨j,rfl⟩
    exact ⟨σ.symm j,congrArg e (σ.apply_symm_apply j)⟩
  rw [boundary_grid _ _ hd,boundary_grid _ _ hd]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [axisOutside,he]
  exact congrArg (_ * ·) (Equiv.prod_comp σ
    (fun i => if r (e i) = k i then (-1 : ℝ) ^ k i else 0))

theorem grid_limit {U : Type*} {l : Filter U} {s : U → Fin m → ℝ}
    (e : Fin m ↪ Fin n) (k : Fin m → ℕ) (hd : WP.dimension g n + 1 ≤ d)
    (hs : ∀ i, Tendsto (fun u => s u i) l (𝓝[>] 0)) :
    Tendsto (fun u => boxMoment (boundaryValue g n) e k (s u)) l
      (𝓝 (sample d k (grid e (boundaryValue g n)))) := by
  rw [boundary_grid e k hd]
  unfold boundaryValue
  simp only [moment_monomial]
  simp_rw [box_expansion]
  refine tendsto_finsetSum _ fun r _ => ?_
  exact (tendsto_finsetProd Finset.univ fun i _ =>
    (power_layer_limit (r (e i)) (k i)).comp (hs i)).const_mul _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap
