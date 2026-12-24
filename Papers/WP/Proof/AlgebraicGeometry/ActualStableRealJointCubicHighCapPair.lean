import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapVolume

/-! The slow axis is first in the moment and second in the ordered box integral. -/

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

def nodes (d : ℕ) : (Fin 2 → Fin (d + 1)) ≃ Fin (d + 1) × Fin (d + 1) where
  toFun z := (z 1,z 0)
  invFun z := ![z.2,z.1]
  left_inv z := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem pair_read (e : Fin 2 ↪ Fin n) (k : Fin 2 → ℕ) (hd : WP.dimension g n + 1 ≤ d) :
    sample d k (grid e (boundaryValue g n)) =
      (orderWeight (k 0) * orderWeight (k 1)) *
        dual d (k 0) (k 1) (fun i j =>
          boxIntegral (boundaryValue g n) [(e 1,radius j),(e 0,radius i)] 0) := by
  let σ := Equiv.swap (0 : Fin 2) 1
  rw [← permute_grid e k hd σ, sample, ← Equiv.sum_comp (nodes d).symm,
    Fintype.sum_prod_type,dual,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : lengths (σ.toEmbedding.trans e) ((nodes d).symm (i,j)) =
      [(e 1,radius j),(e 0,radius i)] := by
    simp [lengths,momentLabels,List.ofFn_succ,σ,nodes,radius]
  rw [grid,he,Fin.prod_univ_two]
  change signed (k (σ 0)) j * signed (k (σ 1)) i * _ = _
  simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right,signed]
  ring

theorem pair_limit {U : Type*} {l : Filter U} {s : U → Fin 2 → ℝ}
    (e : Fin 2 ↪ Fin n) (k : Fin 2 → ℕ) (hd : WP.dimension g n + 1 ≤ d)
    (hs : ∀ i, Tendsto (fun u => s u i) l (𝓝[>] 0)) :
    Tendsto (fun u => boxMoment (boundaryValue g n) e k (s u)) l
      (𝓝 ((orderWeight (k 0) * orderWeight (k 1)) *
        dual d (k 0) (k 1) (fun i j =>
          boxIntegral (boundaryValue g n) [(e 1,radius j),(e 0,radius i)] 0))) := by
  rw [← pair_read e k hd]
  exact grid_limit e k hd hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap
