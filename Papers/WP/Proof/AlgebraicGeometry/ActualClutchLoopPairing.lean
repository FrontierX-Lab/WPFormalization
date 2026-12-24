import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingBoundary

/-! Pair the first Chern classes constructed by summing the actual ordered pinched arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

open ComplexEtale ComplexEtale.Pieces
open StableReal.Joint WP.Geometry.Cohomology

variable {g n : ℕ} (r : 2 < 2 * g + (n + 2))
    {N : ℕ} (U : (domains r).FiniteCover N)

open scoped DirectSum

def lineClass (i : Fin n) : Carrier r := by
  let _ := finiteType r
  exact DirectSum.of (charts r).C.evenClass 1
    (connection (cutoffs r) (comparisons r) i).firstChernQuotient

theorem lineClass_eq (i : Fin n) : lineClass r i = StableReal.Joint.marked r i.succ.succ := by
  let _ := finiteType r
  exact congrArg (DirectSum.of (charts r).C.evenClass 1)
    ((connection (cutoffs r) (comparisons r) i).firstChernQuotient_eq (connections r i.succ.succ))

def retained (d : Fin n → ℕ) : Carrier r :=
  @markedProduct n (Carrier r) (ring r) (lineClass r) d

def pairing (x : Carrier r) : ℝ :=
  integral U (comparisons r) (Separating.representative r x)

theorem pairing_eq (x : Carrier r) : pairing r U x = actualIntegral r x := by
  rw [pairing,integrate_forms,← actual_pair_independent r U]
  exact congrArg (actualPair r) (Separating.class_rep r x)

private theorem remove_two {A : Type} [CommRing A] (p : Fin (n + 2) → A)
    (d : Fin (n + 2) → ℕ) (ha : d 0 = 0) (hb : d 1 = 0) :
    markedProduct p d = markedProduct (fun i : Fin n => p i.succ.succ)
      (fun i => d i.succ.succ) := by
  unfold markedProduct
  rw [Fin.prod_univ_succ (n := n + 1),ha,pow_zero,one_mul,Fin.prod_univ_succ (n := n)]
  have he : d (Fin.succ 0) = 0 := hb
  rw [he,pow_zero,one_mul]

theorem retained_zero (d : Fin (n + 2) → ℕ) (ha : d 0 = 0) (hb : d 1 = 0) :
    pairing r U (retained r (fun i => d i.succ.succ)) = actualMixed r 0 d := by
  rw [pairing_eq,actual_pure]
  apply congrArg (actualIntegral r)
  let _ := ring r
  rw [remove_two (A := Carrier r) _ d ha hb]
  unfold retained
  rw [show lineClass r = (fun i => StableReal.Joint.marked r i.succ.succ)
    from funext (lineClass_eq r)]

theorem retained_value (d : List ℤ) (r : 2 < 2 * g + (d.length + 2))
    (U : (domains r).FiniteCover N) (hd : ∀ a ∈ d, 0 ≤ a) :
    pairing r U (retained r (fun i => (d.get i).toNat)) = geometricPsi g (0 :: 0 :: d) := by
  have hp (a : ℤ) (ha : a ∈ 0 :: 0 :: d) : 0 ≤ a := by
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_rfl
    rcases List.mem_cons.mp h with rfl|h'
    · exact le_rfl
    exact hd _ h'
  rw [geometricPsi_eq g (0 :: 0 :: d) r hp]
  exact retained_zero r U (fun i => ((0 :: 0 :: d).get i).toNat) rfl rfl

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
