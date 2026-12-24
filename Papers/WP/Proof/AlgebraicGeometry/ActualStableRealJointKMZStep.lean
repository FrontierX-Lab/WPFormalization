import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPureField
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZProjection

/-! The factorial-normalized recursion on the actual Chern numbers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
open ComplexEtale.Forget.Descent
open ComplexEtale.Collision (stable_succ)
open WP.External.TopPairing (insertionCoeff)

namespace KMZ

def normalized {g : ℕ} (d : List ℕ) (hs : WP.Stable g d.length) (m : ℕ) : ℝ :=
  actualMixed hs m (fun i => d[i]) / m.factorial

private theorem cons_product {A : Type} [CommRing A] (d : List ℕ) (p : ℕ)
    (z : Fin (d.length + 1) → A) :
    markedProduct z (fun i => (p :: d)[i.val]'i.isLt) =
      z 0 ^ p * ∏ i : Fin d.length, z i.succ ^ d[i] := by
  rw [markedProduct, Fin.prod_univ_succ]
  rfl

def afterInsert {n : ℕ} {A : Type} [CommRing A] (k : A) (x : Fin (n + 1) → A)
    (d : Fin n → ℕ) (p m : ℕ) : A :=
  k ^ m * (x 0 ^ p * ∏ i : Fin n, x i.succ ^ d i)

private theorem cons_eq {A : Type} [CommRing A] (d : List ℕ) (p m : ℕ)
    (k : A) (z : Fin (d.length + 1) → A) :
    mixedProduct k z m (fun i => (p :: d)[i.val]'i.isLt) =
      afterInsert k z (fun i => d[i]) p m :=
  congrArg (k ^ m * ·) (cons_product d p z)

theorem normalized_cons {g : ℕ} (d : List ℕ) (hs : WP.Stable g d.length)
    (p m : ℕ) :
    let ht := stable_succ hs
    normalized (p :: d) ht m = actualIntegral ht
      (@afterInsert d.length _ (ring ht) (kappa₁ ht) (marked ht) (fun i => d[i]) p m) /
        m.factorial := by
  intro ht
  change actualMixed (g := g) (n := d.length + 1) ht m
    (fun i => (p :: d)[i.val]'i.isLt) / m.factorial = _
  rw [actual_mixed_eq]
  exact congrArg (fun x : Carrier ht => actualIntegral ht x / m.factorial)
    (@cons_eq (Carrier ht) (ring ht) d p m (kappa₁ ht) (marked ht))

theorem step {g : ℕ} (d : List ℕ) (hs : WP.Stable g d.length)
    (h : GermForgetful g d.length) (k : ℕ) (hk : 0 < k) :
    (k : ℝ) * normalized d hs k =
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ℝ) * insertionCoeff i.val *
        normalized ((i.val + 2) :: d) (stable_succ hs) (k - (i.val + 1)) := by
  cases k with
  | zero => omega
  | succ m =>
    let ht := stable_succ hs
    let _ := ring ht
    let _ := algebra ht
    have he := projection hs h m (fun i => d[i])
    dsimp only [AtlasUnion.inserted] at he
    conv_lhs => unfold normalized
    rw [he, ← mul_div_assoc, Nat.factorial_succ, Nat.cast_mul,
      mul_div_mul_left _ _ (by positivity), expand_projection, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [projection_coefficient m i.val (Nat.le_of_lt_succ i.isLt), Nat.succ_sub_succ_eq_sub]
    rw [normalized_cons d hs]
    rfl

end KMZ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
