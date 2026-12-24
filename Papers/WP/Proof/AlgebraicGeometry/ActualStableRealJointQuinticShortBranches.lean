import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticShortReadings

/-! Evaluate the separating terms involving a component of genus one or two. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal
open WP.Analysis.DifferentialPolynomials

namespace Sixteen

/-- Apply the original sixteen coefficients to a function of the marking list. -/
def tally (f : List ℤ → ℝ) : ℝ :=
  864 * f [6, 5, 5] +
    5184 * f [7, 5, 4] +
    6912 * f [7, 6, 3] +
    576 * f [8, 4, 4] +
    5184 * f [8, 5, 3] +
    445824 / 7 * f [8, 6, 2] +
    28224 * f [9, 4, 3] +
    259200 / 7 * f [9, 5, 2] -
    24323328 / 35 * f [9, 6] +
    32256 * f [10, 3, 3] +
    1272960 / 7 * f [10, 4, 2] +
    10139904 / 35 * f [10, 5] +
    5194368 / 7 * f [11, 3, 2] -
    11418624 / 5 * f [11, 4] +
    25396416 / 7 * f [12, 2, 2] -
    40386816 / 7 * f [12, 3]

def upper (ψ : ℕ → List ℤ → ℝ) :=
  tally fun L => (2 * (5 : ℝ) + L.length - 1) * ψ 5 (0 :: L)

def loopPart (ψ : ℕ → List ℤ → ℝ) :=
  tally fun L => ψ 4 (0 :: 0 :: 0 :: 0 :: L) / 12

def branch (ψ : ℕ → List ℤ → ℝ) (j : ℕ) :=
  tally fun L => cut ψ 5 L j

theorem boundary_sum (ψ : ℕ → List ℤ → ℝ) :
    tally (boundary ψ 5) = loopPart ψ + branch ψ 1 + branch ψ 2 := by
  simp only [loopPart,branch,tally,five]
  ring

theorem original_sum :
    weightedResidual =
      upper geometricPsi -
        (loopPart geometricPsi + branch geometricPsi 1 + branch geometricPsi 2) := by
  rw [← boundary_sum]
  unfold upper tally weightedResidual residual
  ring

variable (P : PsiTheory)

private def allocated (ψ : ℕ → List ℤ → ℝ) (j : ℕ) (L : List ℤ) :=
  ∑ I ∈ (Finset.range L.length).powerset,
    P.psi j (0 :: 0 :: selected L I) *
      ψ (5-j) (0 :: 0 :: selected L (Finset.range L.length \ I))

private theorem allocated_actual (j : ℕ) (hj : j ≤ 2) (L : List ℤ) :
    cut geometricPsi 5 L j = allocated P geometricPsi j L := by
  rw [cut,Cutting.psi_through_two P hj]
  rfl

private theorem allocated_model (j : ℕ) (L : List ℤ) :
    cut P.psi 5 L j = allocated P P.psi j L := rfl

private def chamber (ψ : ℕ → List ℤ → ℝ) (j : ℕ) (A B : List ℤ) : ℝ :=
  if A.sum = 3 * (j : ℤ) - 1 + A.length then
    P.psi j (0 :: 0 :: A) * ψ (5-j) (0 :: 0 :: B) else 0

variable (ψ : ℕ → List ℤ → ℝ)

private theorem allocation (j : ℕ) (A B : List ℤ) :
    P.psi j (0 :: 0 :: A) * ψ (5-j) (0 :: 0 :: B) = chamber P ψ j A B := by
  unfold chamber
  split
  · rfl
  · next h =>
      have hz : P.psi j (0 :: 0 :: A) = 0 := by
        apply P.vanish
        right
        right
        simp only [List.sum_cons,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]
        omega
      rw [hz,zero_mul]

private theorem pair_allocated (j : ℕ) (x y : ℤ) :
    allocated P ψ j [x,y] = chamber P ψ j [] [x,y] + chamber P ψ j [x] [y] +
      chamber P ψ j [y] [x] + chamber P ψ j [x,y] [] := by
  simp [allocated,show Finset.range 2 = {0, 1} by decide,Finset.sum_powerset_insert,
    List.filter,show ({1} : Finset ℕ).powerset = {∅,{1}} by decide,
    selected,show List.range 2 = [0, 1] by decide,allocation P ψ]
  ring

private theorem triple_allocated (j : ℕ) (x y z : ℤ) :
    allocated P ψ j [x,y,z] =
      chamber P ψ j [] [x,y,z] + chamber P ψ j [x] [y,z] +
      chamber P ψ j [y] [x,z] + chamber P ψ j [z] [x,y] + chamber P ψ j [x,y] [z] +
      chamber P ψ j [x,z] [y] + chamber P ψ j [y,z] [x] + chamber P ψ j [x,y,z] [] := by
  simp [allocated,show Finset.range 3 = {0, 1, 2} by decide,Finset.sum_powerset_insert,
    List.filter,show ({2} : Finset ℕ).powerset = {∅,{2}} by decide,
    selected,show List.range 3 = [0, 1, 2] by decide,allocation P ψ]
  ring

def torusPart :=
  288 * ψ 4 [0,0,7,6] + 216 * ψ 4 [0,0,8,5] + 1176 * ψ 4 [0,0,9,4] +
    2688 * ψ 4 [0,0,10,3] + 216432 / 7 * ψ 4 [0,0,11,2] + 2549952 / 7 * ψ 4 [0,0,12]

def twoPart :=
  3 / 4 * ψ 3 [0,0,5,5] + 6 * ψ 3 [0,0,7,3] +
    387 / 7 * ψ 3 [0,0,8,2] + 10779 / 35 * ψ 3 [0,0,9]

set_option maxHeartbeats 2700000 in
-- All terms with a component of genus one are counted with their label multiplicity.
private theorem one_sum : tally (allocated P ψ 1) = torusPart ψ := by
  obtain ⟨a,b,_⟩ := small_sides P
  norm_num [tally,pair_allocated,triple_allocated,chamber,a,b,torusPart]
  ring

set_option maxHeartbeats 2700000 in
-- Only the three computed genus-two factors survive the dimension test.
private theorem two_sum : tally (allocated P ψ 2) = twoPart ψ := by
  obtain ⟨_,_,a,b,c,_⟩ := small_sides P
  norm_num [tally,pair_allocated,triple_allocated,chamber,a,b,c,twoPart]
  ring

theorem torus_actual : branch geometricPsi 1 = torusPart geometricPsi := by
  unfold branch
  simp only [allocated_actual topologicalPsiTheory 1 (by decide)]
  exact one_sum _ _

theorem torus_model : branch P.psi 1 = torusPart P.psi := by
  unfold branch
  simp only [allocated_model P]
  exact one_sum _ _

theorem two_actual :
    branch geometricPsi 2 =
      20621 / 967680 + 3 / 4 * geometricPsi 3 [0,0,5,5] + 6 * geometricPsi 3 [0,0,7,3] := by
  let T := topologicalPsiTheory
  obtain ⟨_,_,_,_,_,_,_,u,v⟩ := small_sides T
  have a := narrow_agree T 3 _ ((narrow_twos 8 1 (.inr le_rfl)).zeros 2)
  have b := narrow_agree T 3 _ ((narrow_twos 9 0 (.inr (by decide))).zeros 2)
  change geometricPsi 3 [0,0,8,2] = T.psi 3 [0,0,8,2] at a
  change geometricPsi 3 [0,0,9] = T.psi 3 [0,0,9] at b
  unfold branch
  simp only [allocated_actual T 2 (by decide)]
  rw [two_sum,twoPart,a,b,u,v]
  ring

theorem two_model : branch P.psi 2 = 26249 / 967680 := by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩ := small_sides P
  unfold branch
  simp only [allocated_model P]
  rw [two_sum,twoPart,a,b,c,d]
  norm_num

end Sixteen

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
