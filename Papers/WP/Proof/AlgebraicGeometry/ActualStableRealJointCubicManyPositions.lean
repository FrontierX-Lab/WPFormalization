import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyRaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyStartGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapLabels

/-! Connect the actual pair observable to the compact marking permutations. -/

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

open WP.Geometry.Cohomology
open Drop ManyCap JointCap OpenSmoothChartArrows
open Graft PairList Sweep Physical.Surgery Leading Leading.Fixed Function
open MeasureTheory WP.External.TopPairing
attribute [local instance] finiteType

variable {g n m : ℕ} {hr : 2 < 2 * g + (n + m)} {t : Fin (n + m)} {a : ℝ}
    (e : Fin (m + 1) ↪ Fin n)
local notation "I₀" => Fin (Exists.choose (finite hr))
local notation "i₀" l:max => Cutoff.target (FiniteCover.piece (Drop.cover hr) l)
local notation "V" => RealModel (WP.dimension g (n + (m + 1)))

def positions (n : ℕ) (j : Fin (m + 1)) : Equiv.Perm (Fin (n + (m + 1))) :=
  (ManyCap.rotate n (m+1) j).symm

theorem positions_zero (n : ℕ) (j : Fin (m + 1)) :
    positions n j 0 = ⟨j.val, j.isLt.trans_le (Nat.le_add_left _ _)⟩ :=
  (ManyCap.rotate n (m+1) j).symm_apply_eq.mpr (rotate_self n j).symm

theorem positions_old (j : Fin (m + 1)) (u : Fin n) :
    positions n j (ManyCap.old m u).succ = ManyCap.old (m+1) u :=
  (ManyCap.rotate n (m+1) j).symm_apply_eq.mpr (rotate_old j u).symm

theorem positions_injective (n m : ℕ) :
    Function.Injective (fun j : Fin (m + 1) => positions n j 0) := by
  intro i j h
  dsimp only at h
  rw [positions_zero n i,positions_zero n j] at h
  exact Fin.ext (congrArg (fun x : Fin (n + (m + 1)) => x.val) h)

theorem positions_disjoint (b j : Fin (m + 1)) :
    positions n b 0 ≠ positions n j (ManyCap.old m (e j)).succ := by
  rw [positions_zero n b,positions_old j (e j)]
  intro he
  have hx := congrArg Fin.val he
  rw [old_val] at hx
  dsimp only at hx
  omega

theorem many_base_raw (hg : 3 ≤ g) (K : MeasuredCut hr t a) (k : Fin (m + 1) → ℕ)
    (s : ℝ) :
    manyBase hg e K k s =
      K.manyRaw (ManyCap.old m ∘ e) (positions n) (fun i => k i + 1) 0 s := by
  refine Finset.sum_congr rfl fun l _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hz (i : Index (families (stable_succ hr))) :
      (0 : (realDiagram (arrows hr)).closedForms 2).val.val i y = 0 := rfl
  dsimp only [manyDensity]
  rw [hz,add_zero]
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  have h₁ : (manyPairs hg e (j,false)).val = positions n j 0 :=
    (many_fresh hg e j).trans (positions_zero n j).symm
  have h₂ : (manyPairs hg e (j,true)).val = positions n j (ManyCap.old m (e j)).succ := by
    rw [positions_old j (e j),many_old hg e j]
    exact Fin.ext (old_val _ _).symm
  rw [h₁,h₂]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
