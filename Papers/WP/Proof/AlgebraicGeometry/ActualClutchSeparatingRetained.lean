import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingPairing

/-! Only retained markings appear in the ordered separating Chern product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open ComplexEtale ComplexEtale.Pieces
open StableReal.Joint WP.Geometry.Cohomology

variable {g h m n : ℕ} (r : 2 < 2 * g + (m + 1)) (s : 2 < 2 * h + (n + 1))
    {N M : ℕ} (U : (domains r).FiniteCover N) (V : (domains s).FiniteCover M)

open scoped DirectSum

def retained (d : Fin m → ℕ) : Carrier r :=
  @markedProduct m (Carrier r) (ring r) (fun i => marked r i.castSucc) d

private theorem remove_last {A : Type} [CommRing A] (p : Fin (m + 1) → A)
    (d : Fin (m + 1) → ℕ) (hd : d 0 = 0) :
    markedProduct p (d ∘ finRotate _) =
      markedProduct (fun i : Fin m => p i.castSucc) (fun i => d i.succ) := by
  rw [markedProduct,Fin.prod_univ_castSucc,Function.comp_apply,finRotate_last,hd,
    pow_zero,mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply,show finRotate _ i.castSucc = i.succ from finRotate_of_lt i.isLt]

theorem retained_zero (d : Fin (m + 1) → ℕ) (hd : d 0 = 0) :
    actualIntegral r (retained r (fun i => d i.succ)) = actualMixed r 0 d := by
  rw [← actual_pure_permute r d (finRotate _),actual_pure]
  let _ := ring r
  exact congrArg (actualIntegral r) (remove_last (A := Carrier r) (marked r) d hd).symm

theorem retained_value (d : List ℤ) (r : 2 < 2 * g + (d.length + 1)) (hd : ∀ a ∈ d, 0 ≤ a) :
    actualIntegral r (retained r (fun i => (d.get i).toNat)) = geometricPsi g (0 :: d) := by
  have hp (a : ℤ) (ha : a ∈ 0 :: d) : 0 ≤ a := by
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_rfl
    exact hd _ h
  rw [geometricPsi_eq g (0 :: d) r hp]
  exact retained_zero r (fun i => ((0 :: d).get i).toNat) rfl

def retainedPair (d : Fin m → ℕ) (e : Fin n → ℕ) : ℝ :=
  pairing r s U V (retained r d) (retained s e)

theorem retained_pair (d e : List ℤ) (r : 2 < 2 * g + (d.length + 1))
    (s : 2 < 2 * h + (e.length + 1)) (U : (domains r).FiniteCover N)
    (V : (domains s).FiniteCover M) (hd : ∀ a ∈ d, 0 ≤ a) (he : ∀ a ∈ e, 0 ≤ a) :
    retainedPair r s U V (fun i => (d.get i).toNat) (fun i => (e.get i).toNat) =
      geometricPsi g (0 :: d) * geometricPsi h (0 :: e) := by
  rw [retainedPair,pairing_eq,retained_value d r hd,retained_value e s he]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
