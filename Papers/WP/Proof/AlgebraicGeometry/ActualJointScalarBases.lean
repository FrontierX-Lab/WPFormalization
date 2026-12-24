import Papers.WP.Proof.Statements.V5.Foundations.ScalarComplements
import Papers.WP.Proof.Intersection.PrimitiveInitialUpper
import Papers.WP.Proof.Intersection.PrimitiveGenusTwo
import Papers.WP.Proof.Intersection.PrimitiveGenusThreeValues
import Papers.WP.Proof.Intersection.PrimitivePointBounds
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual

/-! Applications to the intersection numbers of the joint WP construction. -/

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_macroscopic_split_entropy :
    ∀ (p c : ℕ) (_hp : 2 ≤ p)
    (_hc : c=1 ∨ c=2) (ε : ℝ) (_hε : 0 < ε) (_hε' : ε ≤ 1/2),
    ∀ δ : ℝ, 0 < δ → ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ j : ℕ,
      ε*g ≤ j → 2*j ≤ g → ∀ s ∈ Finset.range (p-c+1), ∀ Y ∈ Icc (0:ℝ) y₀,
        Real.log (W jointTheory j (s+c) Y*W jointTheory (g-j) (p-s) Y/W jointTheory g p Y) ≤
          -2*(g:ℝ)*binaryEntropy ((j:ℝ)/(g:ℝ))+δ*g :=
  macroscopic_split_entropy jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_fixed_marking_handle_ratio :
    ∀ (p : ℕ) (_hp : 2 ≤ p),
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      W jointTheory (g-1) (p+1) Y/W jointTheory g p Y ≤
        C/(g:ℝ)*(W jointTheory (g-1) (p+2) Y/W jointTheory g p Y) ∧
      W jointTheory (g-1) (p+1) Y/W jointTheory g p Y ≤ C/(g:ℝ) :=
  fixed_marking_handle_ratio jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_one_marking_handle_recovery :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      W jointTheory (g-1) 2 Y/W jointTheory g 1 Y ≤
        C/(g:ℝ)^2*(W jointTheory (g-1) 4 Y/W jointTheory g 2 Y)*(W jointTheory g 2 Y/W
          jointTheory g 1 Y) ∧
      W jointTheory (g-1) 2 Y/W jointTheory g 1 Y ≤ C/(g:ℝ) :=
  one_marking_handle_recovery jointTheory

end WP.V5.Task2.Foundations

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_primitive_initial_upper :
    ∀ (g : ℕ) (d : List ℕ)
    (_hg : 1 ≤ g) (_hn : 1 ≤ d.length) (_hd : ∀ k ∈ d, 0 < k)
    (_hdim : d.sum = dimension g d.length) (_hh : complexity g d.length ≤ 7),
    pureC jointTheory g d ≤ 1/3 :=
  primitive_initial_upper jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_pureC_genus_two_four :
    pureC jointTheory 2 [4] = 35/144 :=
  pureC_genus_two_four jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_pureC_genus_two_two_three :
    pureC jointTheory 2 [2,3] = 1015/3888 :=
  pureC_genus_two_two_three jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_pureC_genus_two_two_two_two :
    pureC jointTheory 2 [2,2,2] = 175/648 :=
  pureC_genus_two_two_two_two jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_pureC_genus_three_two_two_five :
    pureC jointTheory 3 [2,2,5] = 6545/23328 :=
  pureC_genus_three_two_two_five jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_pureC_genus_three_two_three_four :
    pureC jointTheory 3 [2,3,4] = 39235/139968 :=
  pureC_genus_three_two_three_four jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_pureC_genus_three_three_three_three :
    pureC jointTheory 3 [3,3,3] = 714175/2519424 :=
  pureC_genus_three_three_three_three jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_pointEdge_formula :
    ∀ (g : ℕ) (_hg : 1 ≤ g),
    pointEdge jointTheory g = (4 : ℝ)^g*(oddFactorial (3*g-1) : ℝ)/
      (3^(2*g)*Real.Gamma (2*g : ℕ)) * (1/((24 : ℝ)^g*g.factorial)) :=
  pointEdge_formula jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_pointEdge_step :
    ∀ (g : ℕ) (_hg : 1 ≤ g),
    pointEdge jointTheory (g+1) = (1+5/(36*(g : ℝ)*(g+1)))*pointEdge jointTheory g :=
  pointEdge_step jointTheory

end WP

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_primitive_point_edge_initial_data :
    StrictMonoOn (pointEdge jointTheory) (Ici (1:ℕ)) ∧
    Tendsto (pointEdge jointTheory) atTop (𝓝 (1/Real.pi)) ∧
    (∀ g : ℕ, 1 ≤ g → pointEdge jointTheory g < 1/Real.pi) ∧
    (1/Real.pi:ℝ) < 8/25 ∧
    pureC jointTheory 1 [0,2] = 5/18 ∧ pureC jointTheory 1 [0,0,3] = 35/108 ∧
    pureC jointTheory 1 [0,0,2,2] = 25/81 :=
  primitive_point_edge_initial_data jointTheory

end WP.V5.Task2.Foundations
