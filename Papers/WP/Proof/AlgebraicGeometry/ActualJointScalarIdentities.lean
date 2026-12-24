import Papers.WP.Proof.Statements.V5.Foundations.CoreStatements
import Papers.WP.Proof.Volumes.BoundaryPolynomial
import Papers.WP.Proof.Intersection.NormalizedContinuity
import Papers.WP.Proof.Marked.Positivity
import Papers.WP.Proof.Intersection.PositiveRecursion
import Papers.WP.Proof.Statements.IntersectionInterface
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual

/-! Applications to the intersection numbers of the joint WP construction. -/

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_one_boundary_bracket_comparison :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 1 ≤ G ∧ ∀ g ≥ G, ∀ k : ℕ, k ≤ 3*g-2 →
      Real.exp (-C*(Real.log ((g:ℝ)+1))^2) ≤ mixedBracket jointTheory g [k]/wpHarmonicModel g
        [k] ∧
      mixedBracket jointTheory g [k]/wpHarmonicModel g [k] ≤ Real.exp (C*Real.sqrt g) :=
  one_boundary_bracket_comparison jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_prefactor_transport_cancellation :
    (∀ p : ℕ, ∀ Y ∈ Ico (0:ℝ) y₀,
      transportBeta p Y/(A Y*r Y) =
        (1/2:ℝ)*deriv (fun t => Real.log (A t*Theta t)) Y +
          (p:ℝ)/2*deriv (fun t => Real.log (r t)) Y) ∧
    (∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      ∀ Y ∈ Ico (0:ℝ) y₀,
        |deriv (fun t => Real.log (markedF jointTheory g p (XR t)/markedModel g p t)) Y| ≤
          C/((complexity g p:ℝ)*A Y*r Y)) :=
  prefactor_transport_cancellation jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_one_cusp_wp_leading :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      |volumeModel jointTheory g 1 /
        (Real.Gamma (2*(g:ℝ)-1)*(4*Real.pi^2)^(2*g-2)/Real.sqrt (Real.pi*g))-1| ≤
          C*Real.log ((g:ℝ)+1)/(g:ℝ) :=
  one_cusp_wp_leading jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_marked_log_transport_all_markings :
    ∀ (p : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Ico (0:ℝ) y₀,
      |A Y*r Y*deriv (fun t => Real.log (markedF jointTheory g p (XR t))) Y -
        ((complexity g p:ℝ)+transportBeta p Y)| ≤ C/(complexity g p:ℝ) :=
  marked_log_transport_all_markings jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_shifted_kdv_all_stable_genera :
    ∀ (g p : ℕ)
    (_hp : 2 ≤ p) (_hs : Stable g p) (Y : ℝ) (_hY : Y ∈ Icc 0 y₀),
    normalized jointTheory g (1::List.replicate (p-1) 0) Y =
      (if g=0 then 0 else normalized jointTheory (g-1) (List.replicate (p+2) 0) Y/4) +
      3/2*∑ j ∈ Finset.range (g+1), ∑ s ∈ Finset.range (p-1),
        ((p-2).choose s:ℝ)*normalized jointTheory j (List.replicate (s+2) 0) Y *
          normalized jointTheory (g-j) (List.replicate (p-s) 0) Y :=
  shifted_kdv_all_stable_genera jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_constant_one_genus_exchange_all_stable :
    ∀ (g p : ℕ)
    (_hp : 2 ≤ p) (_hs : Stable g p) (Y : ℝ) (_hY : Y ∈ Icc 0 y₀),
    (if g=0 then 0 else W jointTheory (g-1) (p+2) Y) ≤ W jointTheory g p Y :=
  constant_one_genus_exchange_all_stable jointTheory

end WP.V5.Task2.Foundations

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_boundaryVolumeModel_div_eq_profile_tsum :
    ∀ (g n : ℕ) (L : Fin n → ℝ),
    boundaryVolumeModel jointTheory g n L / volumeModel jointTheory g n =
      ∑' d : Fin n → ℕ, profile jointTheory g (List.ofFn d) 0 * boundaryDegreeWeight n L d :=
  boundaryVolumeModel_div_eq_profile_tsum jointTheory

end WP

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_amplitude_kernel_polynomial :
    ∀ (g : ℕ) (d : List ℕ)
    (_hs : Stable g d.length) (_hn : 1 ≤ d.length) (_hd : d.sum ≤ dimension g d.length),
    ∃ Q : MvPolynomial ℕ ℝ, (∀ m, 0 ≤ Q.coeff m) ∧
      Q.IsHomogeneous (complexity g d.length) ∧
      ∀ Y ∈ Icc (0:ℝ) y₀, MvPolynomial.eval (theta Y) Q = normalized jointTheory g d Y :=
  amplitude_kernel_polynomial jointTheory

end WP.V5.Task2.Foundations

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_normalized_continuous :
    ∀ (g : ℕ) (d : List ℕ),
    Continuous (fun Y : Icc (0:ℝ) y₀ => normalized jointTheory g d (Y:ℝ)) :=
  normalized_continuous jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_normalized_pos_valid_nonempty :
    ∀ (g : ℕ) (d : List ℕ)
    (_hn : 1 ≤ d.length) (_hs : Stable g d.length) (_hd : d.sum ≤ dimension g d.length)
    (Y : ℝ) (_hY : Y ∈ Icc 0 y₀),
    0 < normalized jointTheory g d Y :=
  normalized_pos_valid_nonempty jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_normalized_positive_convolution :
    ∀ (g pivot : ℕ) (d : List ℕ) (Y : ℝ)
    (_hh : 2 ≤ complexity g (d.length+1))
    (_hd : (pivot :: d).sum ≤ dimension g (d.length+1)) (_hY : Y ∈ Set.Icc 0 y₀),
    normalized jointTheory g (pivot :: d) Y =
      ∑ l ∈ Finset.range (deficit g (pivot :: d)+1), theta Y l*
        normalizedChildren jointTheory g (pivot+l) (d.map Int.ofNat) Y :=
  normalized_positive_convolution jointTheory

end WP

namespace WP

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_initial_amplitudes :
    ∀ (Y : ℝ) (_hY : Y ∈ Set.Icc 0 y₀),
    normalized jointTheory 0 [0,0,0] Y = 1 ∧ normalized jointTheory 1 [1] Y = 1/8 ∧
    normalized jointTheory 1 [0] Y = theta Y 1/8 :=
  initial_amplitudes jointTheory

end WP

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_positive_recursion_unique :
    ∀ (Y : ℝ) (_hY : Y ∈ Icc 0 y₀)
    (U : ℕ → List ℤ → ℝ)
    (_hzero : ∀ g ds, (¬ Stable g ds.length ∨ (∃ k ∈ ds, k < 0) ∨
      3*(g:ℤ)-3+ds.length < ds.sum) → U g ds = 0)
    (_hperm : ∀ g ds es, ds.Perm es → U g ds = U g es)
    (_hbase₀ : U 0 [0,0,0] = 1) (_hbase₁ : U 1 [1] = 1/8)
    (_hbase₂ : U 1 [0] = theta Y 1/8)
    (_hrec : ∀ g pivot d, 2 ≤ complexity g (d.length+1) →
      (pivot::d).sum ≤ dimension g (d.length+1) →
      U g ((pivot:ℤ)::d.map Int.ofNat) = candidatePositiveRHS U g pivot d Y),
    ∀ g ds, 1 ≤ ds.length → U g ds = normInt jointTheory g ds Y :=
  positive_recursion_unique jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations

open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_primitive_string_dilaton :
    (∀ g : ℕ, ∀ d : List ℕ, Stable g d.length →
      pureC jointTheory g (0::d) = ∑ j ∈ Finset.range d.length,
        if 0 < d[j]! then
          (2*(d[j]!:ℝ)+1)/(3*((complexity g (d.length+1):ℝ)-1))*
            pureC jointTheory g (d.set j (d[j]!-1)) else 0) ∧
    (∀ g : ℕ, ∀ d : List ℕ, Stable g d.length → pureC jointTheory g (1::d) = pureC jointTheory g
      d) ∧
    pureC jointTheory 1 [1] = 1/6 :=
  primitive_string_dilaton jointTheory

end WP.V5.Task2.Foundations
