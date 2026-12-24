import Mathlib.Algebra.Group.End
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPMarkedHandleAdjointTests

/-! The actual ordered handle relation is natural under a group map. -/

noncomputable section

namespace WP.V5.GenuineChildCut

variable {G H : Type*} [Group G] [Group H]

theorem actualMarkedHandleWord_map (f : G →* H) (a b : G) :
    f (actualMarkedHandleWord a b) = actualMarkedHandleWord (f a) (f b) := by
  simp only [actualMarkedHandleWord, map_mul, map_inv]

theorem actualMarkedHandlePrefix_map (f : G →* H) {n : ℕ}
    (A B : Fin n → G) (i : Fin (n + 1)) :
    f (actualMarkedHandlePrefix A B i) = actualMarkedHandlePrefix (f ∘ A) (f ∘ B) i := by
  induction i using Fin.induction with
  | zero => rw [actualMarkedHandlePrefix_zero, map_one, actualMarkedHandlePrefix_zero]
  | succ j ih =>
    rw [actualMarkedHandlePrefix_succ, map_mul, ih, actualMarkedHandleWord_map,
      actualMarkedHandlePrefix_succ]
    simp only [Function.comp_apply]

/-- In a common real or dual frame, the entire actual ordered word is conjugated once. -/
theorem actualMarkedHandlePrefix_conj {n : ℕ} (C : G) (A B : Fin n → G) (i : Fin (n + 1)) :
    actualMarkedHandlePrefix (fun k => C * A k * C⁻¹) (fun k => C * B k * C⁻¹) i =
      C * actualMarkedHandlePrefix A B i * C⁻¹ :=
  (actualMarkedHandlePrefix_map (MulAut.conj C).toMonoidHom A B i).symm

end WP.V5.GenuineChildCut
