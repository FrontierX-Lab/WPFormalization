import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighAxes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighJointFront
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldActual

/-! Actual descendant identities and the physical volume through genus six. -/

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

theorem geometric_front_axes {g : ℕ} (hg : 3 ≤ g) (p q n : ℕ)
    (hd : p + q ≤ WP.dimension g (2 + n)) :
    mixedGap topologicalPsiTheory g (p :: q :: List.replicate n 0)
      (WP.dimension g (2 + n) - (p + q)) = 0 := by
  let t : Fin (2 + n) := ⟨1, by omega⟩
  let u : Fin (2 + n) := ⟨0, by omega⟩
  have htu : t ≠ u := fun h => absurd (congrArg Fin.val h) (by decide : (1 : ℕ) ≠ 0)
  have h := geometric_two_axes hg htu p q hd
  rw [high_axis_degrees htu rfl rfl,show 2 + n - 2 = n by omega] at h
  exact h

theorem geometric_psi_through_six {g : ℕ} (hg : g ≤ 6) :
    geometricPsi g = topologicalPsiTheory.psi g := by
  rcases hg.eq_or_lt with rfl|ht
  · exact funext (AxisBound.six (fun i j n _ _ => geometric_front_axes (by decide) i j n))
  exact geometric_psi_through_five (by omega)

theorem geometric_dvv_through_six {g : ℕ} (hg : g ≤ 6)
    (pivot : ℕ) (d : List ℤ) (h₀ : ∀ k ∈ d, 0 ≤ k)
    (hc : 2 ≤ complexity g (d.length + 1)) :
    weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d := by
  have hw {k : ℕ} (hk : k ≤ 6) (e : List ℤ) :
      weighted geometricPsi k e = weighted topologicalPsiTheory.psi k e :=
    congrArg (doubleWeight e * ·) (congrFun (geometric_psi_through_six hk) e)
  rw [hw hg,topologicalPsiTheory.dvv g pivot d h₀ hc,dvvRHS,dvvRHS]
  simp only [hw hg,hw (show g - 1 ≤ 6 by omega)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun I _ => ?_
  have hj' : j ≤ g := Finset.mem_range_succ_iff.mp hj
  rw [hw (hj'.trans hg),hw ((Nat.sub_le _ _).trans hg)]

theorem geometric_volume_through_six {g n : ℕ} (hg : g ≤ 6) (hs : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L :=
  measured_of_agreement topologicalPsiTheory (geometric_psi_through_six hg) hs L hL

def HigherAxes (g : ℕ) : Prop :=
  ∀ (p : List ℕ) (n : ℕ), 3 ≤ p.length → p.length ≤ (g - 1) / 2 →
    (∀ i ∈ p, 1 ≤ i) → p.sum ≤ WP.dimension g (p.length + n) →
    mixedGap topologicalPsiTheory g (p ++ List.replicate n 0)
      (WP.dimension g (p.length + n) - p.sum) = 0

theorem geometric_dvv_iff_higher_axes :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      ∀ g : ℕ, 7 ≤ g → HigherAxes g := by
  rw [geometric_dvv_iff_high_axes]
  constructor
  · intro h g hg p n hl
    exact h g (by omega) p n (by omega)
  intro h g hg p n hl hu hp hs
  by_cases ha : 3 ≤ p.length
  · exact h g (by omega) p n ha hu hp hs
  have he : p.length = 2 := by omega
  rcases p with _ | ⟨i,_ | ⟨j, _ | ⟨k,p⟩⟩⟩ <;> try simp at he
  simp only [List.sum_cons,List.sum_nil,add_zero] at hs ⊢
  exact geometric_front_axes (by omega) i j n hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
