import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedNormalized
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZString
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZDilaton

/-! Lower the marked exponents in the mixed comparison by one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Forget.Descent WP.External.TopPairing
open Collision (prepend lower stable_succ string_algebra dilaton_algebra)


variable {g m : ℕ} (d : List ℕ) (hs : WP.Stable g d.length)

theorem mixed_lower_list (i : Fin d.length) :
    List.ofFn (lower (fun j : Fin d.length => d[j]) i) = d.set i.val (d[i] - 1) := by
  apply List.ext_getElem
  · simp
  intro j hj _
  have hj' : j < d.length := by simpa using hj
  rw [List.getElem_ofFn,List.getElem_set]
  by_cases h : i.val = j
  · subst j
    simp only [lower,Function.update_self,ite_true]
  have hne : (⟨j,hj'⟩ : Fin d.length) ≠ i := fun e => h (congrArg Fin.val e.symm)
  simp only [lower,Function.update_of_ne hne,ite_eq_right h]
  rfl

theorem mixed_lower_sum (i : Fin d.length) (hi : d[i] ≠ 0) :
    (d.set i.val (d[i] - 1)).sum + 1 = d.sum := by
  rw [(List.set_perm_cons_eraseIdx i.isLt _).sum_eq,
    ← (List.getElem_cons_eraseIdx_perm i.isLt).sum_eq]
  simp only [List.sum_cons]
  change d[i] - 1 + (d.eraseIdx i.val).sum + 1 = d[i] + (d.eraseIdx i.val).sum
  omega

theorem normalized_of_list {n : ℕ} (hs : WP.Stable g n) (q : Fin n → ℕ) (e : List ℕ)
    (he : List.ofFn q = e) (h : WP.Stable g e.length) :
    actualMixed hs m q / m.factorial = KMZ.normalized e h m := by
  have hn : n = e.length := by
    simpa only [List.length_ofFn] using congrArg List.length he
  subst n
  have hq : q = fun i : Fin e.length => e[i] := by
    apply List.ofFn_injective
    rw [he]
    exact List.ofFn_getElem.symm
  subst q
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
