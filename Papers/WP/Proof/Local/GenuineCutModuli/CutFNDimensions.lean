import Papers.WP.Proof.Local.Targets.FNDomain
import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct

/-! Exact dimensions of the original marked parent plane and the cut faces. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut

open WP.External WP.V5.Local.Statements
open scoped BigOperators

/-- The actual ordered cut has one independent length-twist pair per edge,
and the remaining coordinates are exactly those of its stable components. -/
theorem pantsDimension_cut_add {g n r : ℕ} (D : MulticurveCutData n r)
    (hg : WP.Stable g n) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    pantsDimension g n = r + ∑ c, pantsDimension (D.genus c) (D.boundaryCount c) := by
  have hParent : pantsDimension g n + 3 = 3 * g + n := by
    unfold pantsDimension
    exact Nat.sub_add_cancel (show 3 ≤ 3 * g + n from by unfold WP.Stable at hg; omega)
  have hChildRow (c : Fin D.components) :
      pantsDimension (D.genus c) (D.boundaryCount c) + 3 = 3 * D.genus c + D.boundaryCount c := by
    unfold pantsDimension
    have h := st c
    unfold WP.Stable at h
    exact Nat.sub_add_cancel (by omega)
  have hChild : (∑ c, (pantsDimension (D.genus c) (D.boundaryCount c) + 3)) =
      ∑ c, (3 * D.genus c + D.boundaryCount c) := Finset.sum_congr rfl (fun c _ => hChildRow c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    D.sum_boundaryCount, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hChild
  simp only [Nat.nsmul_eq_mul] at hChild
  omega

end WP.V5.GenuineChildCut
