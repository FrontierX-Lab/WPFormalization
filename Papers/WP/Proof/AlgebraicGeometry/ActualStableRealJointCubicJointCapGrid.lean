import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapProbe

/-! Evaluate the double interpolation functional on both length variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology


variable {d : ℕ}

def grid (f : (Fin 2 → ℝ) → ℝ) (i j : Fin (d + 1)) :=
  boxIntegral f [(1,radius j),(0,radius i)] 0

theorem grid_monomial (a : ℝ) (k : Fin 2 → ℕ) (i j : Fin (d + 1)) :
    grid (fun L => a * lengthPower k L) i j =
      a * (momentPower (k 1 + 1) (node j) * momentPower (k 0 + 1) (node i)) := by
  let p := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  let z : Fin 2 → ℝ := ![node j,node i]
  have hz : ∀ l, 0 ≤ z l := by
    intro l
    fin_cases l <;> simp [z,node]
  have hp : axisOutside p k = 1 := by
    apply Finset.prod_eq_one
    intro l _
    exact ite_eq_left (show l ∈ Set.range p from (Equiv.swap (0 : Fin 2) 1).surjective l)
  have he := box_axis_power p k a hz
  rw [hp,mul_one,Fin.prod_univ_two] at he
  simpa [grid,momentLabels,List.ofFn_succ,p,z,radius] using he

theorem grid_sum (S : Finset (Fin 2 → ℕ)) (c : (Fin 2 → ℕ) → ℝ)
    (i j : Fin (d + 1)) :
    grid (fun L => ∑ k ∈ S, c k * lengthPower k L) i j =
      ∑ k ∈ S, grid (fun L => c k * lengthPower k L) i j := by
  have hc (k : Fin 2 → ℕ) : Continuous (fun L => c k * lengthPower k L) := by
    unfold lengthPower momentPower
    fun_prop
  suffices ∀ (q : List (Fin 2 × ℝ)) L,
      boxIntegral (fun y => ∑ k ∈ S, c k * lengthPower k y) q L =
      ∑ k ∈ S, boxIntegral (fun y => c k * lengthPower k y) q L from
    this [(1,radius j),(0,radius i)] 0
  intro q L
  induction q generalizing L with
  | nil => rfl
  | cons a q ih =>
    simp_rw [boxIntegral,ih,Finset.mul_sum]
    refine intervalIntegral.integral_finsetSum fun k _ => ?_
    have he : Continuous (fun x : ℝ => update L a.1 x) :=
      (cont_update a.1).comp (continuous_const.prodMk continuous_id)
    exact (continuous_id.mul ((box_cont (hc k) q).comp he)).intervalIntegrable _ _

theorem probe_sum {ι : Type} (S : Finset ι) (f : ι → Fin (d + 1) → Fin (d + 1) → ℝ) :
    probe d (fun i j => ∑ k ∈ S, f k i j) = ∑ k ∈ S, probe d (f k) := by
  simp only [probe,Finset.mul_sum]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem probe_grid {g : ℕ} (hd : WP.dimension g 2 + 1 ≤ d) (hg : 2 ≤ WP.dimension g 2) :
    4 * probe d (grid (boundaryValue g 2)) =
      momentCoefficient (fun _ : Fin 2 => 1)
        (geometricBracket (cohomologyData g 2) (fun _ => 1)) := by
  let S := degreeTuples g 2
  let c (k : Fin 2 → ℕ) := momentCoefficient k (geometricBracket (cohomologyData g 2) k)
  have he : boundaryValue g 2 = fun L => ∑ k ∈ S, c k * lengthPower k L := by
    unfold boundaryValue
    simp only [moment_monomial]
    rfl
  have hs : (fun _ : Fin 2 => 1) ∈ S := by
    simpa only [S,mem_degreeTuples_iff,Fin.sum_univ_two] using hg
  rw [he]
  have hgrid : grid (d := d) (fun L => ∑ k ∈ S, c k * lengthPower k L) =
      fun i j => ∑ k ∈ S, grid (fun L => c k * lengthPower k L) i j :=
    funext fun i => funext fun j => grid_sum _ _ i j
  rw [hgrid,probe_sum]
  have hk (k : Fin 2 → ℕ) (h : k ∈ S) :
      probe d (grid (fun L => c k * lengthPower k L)) =
        if k = fun _ => 1 then c k / 4 else 0 := by
    have hh : k ∈ degreeTuples g 2 := h
    rw [mem_degreeTuples_iff,Fin.sum_univ_two] at hh
    have ht : (k 0 = 1 ∧ k 1 = 1) ↔ k = fun _ => 1 := by
      constructor
      · intro hp
        funext i
        fin_cases i
        · exact hp.1
        exact hp.2
      rintro rfl
      exact ⟨rfl,rfl⟩
    have hmono : grid (d := d) (fun L => c k * lengthPower k L) = fun i j =>
        c k * (momentPower (k 1 + 1) (node j) * momentPower (k 0 + 1) (node i)) :=
      funext fun i => funext fun j => grid_monomial (c k) k i j
    rw [hmono,probe_single _ (by omega) (by omega)]
    simp only [ht]
  rw [Finset.sum_congr rfl hk,Finset.sum_ite_eq' _ _ _,ite_eq_left hs]
  change 4 * (c (fun _ => 1) / 4) = c (fun _ => 1)
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
