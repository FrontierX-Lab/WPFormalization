import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighSix
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticComplete

/-! The unmodified geometric DVV identity in all genera and its actual interface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set
open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Physical.Boundary

open Drop

theorem geometric_all_axes {g n m : ℕ} (hg : 3 ≤ g) (h : m + 1 ≤ n)
    (k : Fin (m + 1) → ℕ) (hs : ∑ j, k j ≤ WP.dimension g n) :
    mixedGap topologicalPsiTheory g (List.ofFn k ++ List.replicate (n - (m + 1)) 0)
      (WP.dimension g n - ∑ j, k j) = 0 := by
  let hr : 2 < 2 * g + (n + m) := by omega
  have hp := turnRadius_pos
  have ha : 0 < (turnRadius / 2) ^ 2 / 2 := by positivity
  obtain ⟨K,hK,_,hN,_⟩ := common_sweeps hr (by omega)
    (ManyCap.old m (Fin.castLEEmb h 0)) ha le_rfl
  have hl : WP.dimension g n < WP.dimension g (n + (m + 1)) := by
    unfold WP.dimension
    omega
  have hd (i) := (Finset.single_le_sum (f := k)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt (hs.trans_lt hl)
  have hz := many_annular_vanishing (Fin.castLEEmb h) hg K hK hN k hd
  have ht := many_front_gap hg h K hN topologicalPsiTheory k
  rw [ite_eq_left hs] at ht
  have he := tendsto_nhds_unique ht hz
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num))
  exact (mul_eq_zero.mp he').resolve_left (by positivity)

theorem geometric_dvv (g pivot : ℕ) (d : List ℤ)
    (hd : ∀ k ∈ d, 0 ≤ k) (hc : 2 ≤ complexity g (d.length + 1)) :
    weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d := by
  refine geometric_dvv_iff_higher_axes.mpr ?_ g pivot d hd hc
  intro a ha p n hl _ _ hs
  rcases p with _ | ⟨i,p⟩
  · simp at hl
  let k : Fin (p.length + 1) → ℕ := (i :: p).get
  have hk : List.ofFn k = i :: p := List.ofFn_get _
  have hsum : ∑ j, k j = (i :: p).sum := by rw [← List.sum_ofFn,hk]
  have H := geometric_all_axes (g := a) (n := p.length + 1 + n) (by omega)
    (Nat.le_add_right _ n) k (by rw [hsum]; exact hs)
  rw [hk,hsum,Nat.add_sub_cancel_left] at H
  exact H

theorem geometric_higher : Cutting.HigherBoundary :=
  higher_iff_from_five.mpr (actual_dvv_iff_from_five.mp geometric_dvv)

def jointTheory : PsiTheory :=
  actualPsiTheory (actual_boundary_from_three.mpr geometric_higher)

theorem joint_dvv :
    jointTheory.psi = geometricPsi ∧
    ∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted jointTheory.psi g ((pivot : ℤ) :: d) = dvvRHS jointTheory.psi g pivot d :=
  ⟨rfl, jointTheory.dvv⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
