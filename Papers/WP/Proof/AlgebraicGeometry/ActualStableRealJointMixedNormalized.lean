import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedPullDifference

/-! Mixed recursions on all actual stable fibres, including the logarithmic insertions. -/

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

variable {g : ℕ} (d : List ℕ) (hs : WP.Stable g d.length)

theorem mixedPull_product {A : Type} [CommRing A] (m p : ℕ) (k : A)
    (y : Fin (d.length + 1) → A) :
    mixedPull p m (fun i => d[i]) A k y =
      (k - y 0) ^ m * (y 0 ^ p * ∏ i : Fin d.length, y i.succ ^ d[i]) := by
  simp only [mixedPull,FullInclusion.product,prepend,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ]

theorem normalized_difference (m p : ℕ) :
    KMZ.normalized (p :: d) (stable_succ hs) m =
      actualPull hs p m (fun i => d[i]) / m.factorial +
        ∑ i : Fin m, insertionCoeff i.val *
          KMZ.normalized ((i.val + 1 + p) :: d) (stable_succ hs) (m - (i.val + 1)) := by
  let ht := stable_succ hs
  let _ := ring ht
  let _ := algebra ht
  simp_rw [normalized_cons d hs]
  rw [actualPull,mixedPull_product]
  exact mixedPull_difference (actualIntegral ht) (kappa₁ ht) (marked ht 0)
    (@FullInclusion.product d.length _ (ring ht) (fun i => marked ht i.succ) (fun i => d[i])) m p

theorem normalized_string (m : ℕ) :
    KMZ.normalized (0 :: d) (stable_succ hs) m =
      (∑ i : Fin d.length, if d[i] = 0 then 0 else
        actualMixed hs m (lower (fun j => d[j]) i) / m.factorial) +
      ∑ i : Fin m, insertionCoeff i.val *
        KMZ.normalized ((i.val + 1) :: d) (stable_succ hs) (m - (i.val + 1)) := by
  rw [normalized_difference d hs,actualPull_string,Finset.sum_div]
  simp only [Nat.add_zero,ite_div,zero_div]

theorem normalized_dilaton (m : ℕ) :
    KMZ.normalized (1 :: d) (stable_succ hs) m =
      (2 * (g : ℝ) - 2 + d.length) * KMZ.normalized d hs m +
      ∑ i : Fin m, insertionCoeff i.val *
        KMZ.normalized ((i.val + 2) :: d) (stable_succ hs) (m - (i.val + 1)) := by
  rw [normalized_difference d hs,actualPull_dilaton,mul_div_assoc]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
