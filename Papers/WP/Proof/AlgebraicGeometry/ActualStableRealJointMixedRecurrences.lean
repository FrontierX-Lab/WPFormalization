import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedLowering

/-! Agreement of the mixed string and dilaton recursions at every admissible degree. -/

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


open KMZ

def MixedAgreement (g : ℕ) (d : List ℕ) (m : ℕ) : Prop :=
  ∀ hs : WP.Stable g d.length, d.sum + m = WP.dimension g d.length →
    KMZ.normalized d hs m = backgroundSum g d m

variable {g m : ℕ} {d : List ℕ} (hs : WP.Stable g d.length)
  (ih : ∀ e r, List.length e + r < d.length + 1 + m → MixedAgreement g e r)

include hs ih

theorem mixed_zero_step : MixedAgreement g (0 :: d) m := by
  intro _ hd
  simp only [List.sum_cons,List.length_cons,zero_add] at hd
  rw [normalized_string d hs,backgroundSum_string g d m hs,← Fin.sum_univ_eq_sum_range]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [show d[i.val]! = d[i] by simp [i.isLt]]
    split
    · rfl
    next hi =>
      let e := d.set i.val (d[i] - 1)
      have he : e.length = d.length := List.length_set
      have ht : WP.Stable g e.length := he.symm ▸ hs
      refine (normalized_of_list hs _ e (mixed_lower_list d i) ht).trans
        (ih e m (by omega) ht ?_)
      have hx : e.sum + 1 = d.sum := mixed_lower_sum d i hi
      unfold WP.Stable at hs
      unfold WP.dimension at hd ⊢
      omega
  apply Finset.sum_congr rfl
  intro i _
  refine congrArg (insertionCoeff i.val * ·) (ih ((i.val + 1) :: d) _ ?_ (stable_succ hs) ?_)
  · simp only [List.length_cons]
    omega
  simp only [List.sum_cons,List.length_cons]
  omega

theorem mixed_one_step : MixedAgreement g (1 :: d) m := by
  intro _ hd
  simp only [List.sum_cons,List.length_cons] at hd
  rw [normalized_dilaton d hs,backgroundSum_dilaton g d m hs]
  apply congrArg₂ (· + ·)
  · refine congrArg (_ * ·) (ih _ _ (by omega) hs ?_)
    unfold WP.Stable at hs
    unfold WP.dimension at hd ⊢
    omega
  apply Finset.sum_congr rfl
  intro i _
  refine congrArg (insertionCoeff i.val * ·) (ih ((i.val + 2) :: d) _ ?_ (stable_succ hs) ?_)
  · simp only [List.length_cons]
    omega
  simp only [List.sum_cons,List.length_cons]
  omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
