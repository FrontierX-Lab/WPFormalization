import Papers.WP.Proof.AlgebraicGeometry.ActualComplexStringDilatonMixed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPureIdentification

/-! Signed lists, lowering of a positive marking, and vanishing at a negative marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces



open StableReal.Joint
variable {g : ℕ} (d : List ℤ)

def degrees (d : List ℤ) (i : Fin d.length) : ℕ := d[i].toNat

theorem psi_cons (hr : WP.Stable g d.length) (hd : ∀ k ∈ d, 0 ≤ k) (p : ℕ) :
    geometricPsi g ((p : ℤ) :: d) =
      actualMixed (stable_succ hr) 0 (prepend p (degrees d)) := by
  rw [geometricPsi_eq g ((p : ℤ) :: d) (stable_succ hr) (by simpa using hd)]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [prepend]
  | succ i => simp [prepend,degrees]

theorem psi_lower (hr : WP.Stable g d.length) (hd : ∀ k ∈ d, 0 ≤ k) (i : Fin d.length) :
    geometricPsi g (d.set i.val (d[i] - 1)) =
      if degrees d i = 0 then 0 else actualMixed hr 0 (lower (degrees d) i) := by
  have hi := hd _ (List.get_mem d i)
  change 0 ≤ d[i] at hi
  split
  next hz =>
    unfold degrees at hz
    apply geometricPsi_vanish
    have e := List.set_perm_cons_eraseIdx (l := d) i.isLt (d[i] - 1)
    exact Or.inr (Or.inl ⟨d[i] - 1,e.mem_iff.mpr (by simp),by omega⟩)
  next hz =>
    unfold degrees at hz
    rw [← geometricPsi_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    intro j hj hk
    have hj' : j < d.length := by simpa using hj
    rw [List.getElem_map,List.getElem_ofFn,List.getElem_set]
    by_cases h : i.val = j
    · subst j
      simp only [lower, degrees, Function.update_self,ite_true]
      change d[i] - 1 = ((d[i].toNat - 1 : ℕ) : ℤ)
      omega
    have hne : (⟨j,hj'⟩ : Fin d.length) ≠ i := fun e => h (congrArg Fin.val e.symm)
    simp only [lower,Function.update_of_ne hne,degrees,ite_eq_right h]
    exact (Int.toNat_of_nonneg (hd _ (List.getElem_mem hj'))).symm

theorem psi_lower_negative (g : ℕ) (hn : ∃ k ∈ d, k < 0) (i : Fin d.length) :
    geometricPsi g (d.set i.val (d[i] - 1)) = 0 := by
  apply geometricPsi_vanish
  right
  left
  obtain ⟨k,hk,hlt⟩ := hn
  have e := List.set_perm_cons_eraseIdx (l := d) i.isLt (d[i] - 1)
  rcases List.mem_cons.mp ((List.getElem_cons_eraseIdx_perm i.isLt).mem_iff.mpr hk) with h | h
  · change k = d[i] at h
    exact ⟨d[i] - 1,e.mem_iff.mpr (by simp),by omega⟩
  exact ⟨k,e.mem_iff.mpr (List.mem_cons_of_mem _ h),hlt⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
