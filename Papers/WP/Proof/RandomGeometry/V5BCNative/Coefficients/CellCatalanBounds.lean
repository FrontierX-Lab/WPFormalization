import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellDictionary
import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-! Uniform ACTUAL coefficient bounds in a genuine initial disk, obtained from
the original angle box and the exact finite Catalan shape count. These bounds
are exponential, not the requested critical n^(-3/2) bound. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP Set MeasureTheory
open scoped ENNReal

lemma actual_cell_mass_box_bound (θ:ℝ) (s:Shape) :
    cellMeasure θ s univ ≤ (ENNReal.ofReal (Real.pi^2))^s.numNodes := by
  rw [←actual_cellMeasure_dictionary,WP.V5.BC.cellMeasure,Measure.restrict_apply_univ]
  let box:Set (Coordinates s):=Set.pi univ (fun _:Fin s.numNodes=>Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) Real.pi)
  have hsub:{x:Coordinates s | WP.V5.BC.Admissible θ s x}⊆box := by
    intro x hx i _
    exact WP.V5.BC.admissible_coordinates_box θ s x hx i
  apply (measure_mono hsub).trans_eq
  change (Measure.pi (fun _:Fin s.numNodes=>(volume:Measure (ℝ×ℝ))))
    (Set.pi univ (fun _:Fin s.numNodes=>Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) Real.pi))=_
  rw [Measure.pi_pi]
  simp only [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,sub_zero,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  rw [←ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  ring

lemma actual_coefficient_catalan_bound (n:ℕ) (θ:ℝ) :
    treeCoefficient (n+1) θ ≤ (catalan n:ℝ≥0∞)*(ENNReal.ofReal (Real.pi^2))^n := by
  classical
  unfold treeCoefficient
  rw [tsum_eq_sum (s:=BinaryTree.treesOfNumNodesEq n)]
  · calc
      _ ≤ ∑ s ∈ BinaryTree.treesOfNumNodesEq n,(ENNReal.ofReal (Real.pi^2))^n := by
        apply Finset.sum_le_sum
        intro s hs
        have hnodes:=BinaryTree.mem_treesOfNumNodesEq.mp hs
        have hleaves:s.numLeaves=n+1:=by rw [BinaryTree.numLeaves_eq_numNodes_succ,hnodes]
        rw [ite_eq_left hleaves]
        exact (actual_cell_mass_box_bound θ s).trans_eq (by rw [hnodes])
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,
          BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  · intro s hs
    have hn:s.numLeaves≠n+1:=by
      intro h
      apply hs
      apply BinaryTree.mem_treesOfNumNodesEq.mpr
      rw [BinaryTree.numLeaves_eq_numNodes_succ] at h
      omega
    exact ite_eq_right hn

lemma catalan_le_four_power (n:ℕ) : catalan n ≤ 4^n := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)

lemma actual_coefficient_real_exponential_bound (n:ℕ) (θ:ℝ) :
    (treeCoefficient (n+1) θ).toReal ≤ (4*Real.pi^2)^n := by
  have hbound:=ENNReal.toReal_mono (by finiteness)
    (actual_coefficient_catalan_bound n θ)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sq_nonneg Real.pi)] at hbound
  have hcat:(catalan n:ℝ) ≤ (4:ℝ)^n:=by exact_mod_cast catalan_le_four_power n
  exact hbound.trans (by rw [mul_pow];gcongr)

end WP.V5.Brownian.BC.CoefficientRoot
