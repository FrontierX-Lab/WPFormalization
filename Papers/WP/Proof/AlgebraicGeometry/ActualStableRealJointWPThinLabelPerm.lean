import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinJointCriterion
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation

/-! Relabel the erasure and reinsertion of a physical cuff without changing the mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

theorem set_ofFn (L : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    (List.ofFn L).set i.val x = List.ofFn (Function.update L i x) := by
  apply List.ext_getElem
  · simp
  intro j h₁ h₂
  have hj : j < n := by simpa using h₂
  by_cases h : j = i.val
  · subst j
    simp
  have he : (⟨j,hj⟩ : Fin n) ≠ i := by exact fun he => h (congrArg Fin.val he)
  rw [List.getElem_set_ne (Ne.symm h),List.getElem_ofFn,List.getElem_ofFn,
    Function.update_of_ne he]

def padded (L : Fin n → ℝ) (k : ℕ) := List.ofFn L ++ List.replicate k 0

theorem child_perm (L : Fin n → ℝ) (i : Fin n) (k : ℕ) (x : ℝ) :
    (padded (Function.update L i x) k).Perm (x :: rest L i k) := by
  have hi : i.val < (List.ofFn L).length := by simp
  have h : i.val ≤ ((List.ofFn L).eraseIdx i.val).length := by
    rw [List.length_eraseIdx,ite_eq_left hi]
    omega
  have hp := List.perm_insertIdx x _ h
  rw [List.insertIdx_eraseIdx_self hi.ne,set_ofFn] at hp
  exact hp.append_right _

theorem source_perm {L : Fin n → ℝ} {i : Fin n} (k : ℕ) (hi : L i = 0) :
    (padded L (k+1)).Perm (0 :: 0 :: rest L i k) := by
  have hp := child_perm L i k (L i)
  rw [Function.update_eq_self,hi] at hp
  unfold padded at hp ⊢
  rw [List.replicate_succ]
  exact List.perm_middle.trans (hp.cons _)

theorem reindex {n m : ℕ} {L : Fin n → ℝ} {M : Fin m → ℝ}
    (h : (List.ofFn L).Perm (List.ofFn M)) : (V) g n L = (V) g m M := by
  classical
  have hf (a : ℝ) : Fintype.card {i // M i = a} = Fintype.card {i // L i = a} := by
    have hc := (h.symm.map (fun k => if k = a then (1 : ℕ) else 0)).sum_eq
    simpa only [Fintype.card_subtype,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      Finset.sum_boole,Nat.cast_id] using hc
  let u (a : ℝ) := Fintype.equivOfCardEq (hf a)
  have he : L ∘ (Equiv.ofFiberEquiv u) = M := funext (Equiv.ofFiberEquiv_map u)
  rw [← he,boundaryVolumeModel_reindex]

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
