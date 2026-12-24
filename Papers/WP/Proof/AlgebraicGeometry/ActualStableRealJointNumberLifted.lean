import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutKappa

/-! Odd expansion of the numerical volumes, independent of any geometric pairing law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open Finset

open Leading MeasureTheory WP.V5.GenuineChildCut

abbrev standard := WP.Analysis.DifferentialPolynomials.topologicalPsiTheory

def paired : Family := fun g L => WP.boundaryVolumeModel standard g L.length L.get

def lifted (g : ℕ) (L : List ℝ) : ℝ := L.prod * stable paired g L

def coeff (g : ℕ) {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  if WP.Stable g n ∧ ∑ i, d i ≤ WP.dimension g n then
    WP.mixedBracket standard g (List.ofFn d) / 4 ^ (∑ i, d i)
  else 0

theorem weighted_value (g : ℕ) {n : ℕ} (L : Fin n → ℝ) (hs : WP.Stable g n) :
    (∏ i, L i) * WP.boundaryVolumeModel standard g n L =
      ∑ d ∈ WP.degreeTuples g n, coeff g d * oddProduct d L := by
  rw [WP.boundaryVolumeModel,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [coeff,ite_eq_left ⟨hs,(WP.mem_degreeTuples_iff _ _ _).mp hd⟩,← weighted_monomial]
  field_simp

theorem lifted_sum (g : ℕ) (L : List ℝ) :
    lifted g L =
      ∑ d ∈ WP.degreeTuples g L.length, coeff g d * oddProduct d L.get := by
  rw [lifted,stable]
  split
  next hs => rw [paired,← weighted_value _ _ hs,← List.prod_ofFn,List.ofFn_get]
  next h =>
    simp [coeff,h]

def oneCoeff (g : ℕ) (L : List ℝ) (d : Fin (L.length + 1) → ℕ) :=
  coeff g d * oddProduct (fun i => d i.succ) L.get

def twoCoeff (g : ℕ) (L : List ℝ) (d : Fin (L.length + 2) → ℕ) :=
  coeff g d * oddProduct (fun i => d i.succ.succ) L.get

theorem lifted_one (g : ℕ) (L : List ℝ) (t : ℝ) :
    lifted g (t :: L) =
      ∑ d ∈ WP.degreeTuples g (L.length + 1), oneCoeff g L d * M (2 * d 0 + 1) t := by
  rw [lifted_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [oneCoeff,oddProduct_cons]
  ring

theorem lifted_two (g : ℕ) (L : List ℝ) (t s : ℝ) :
    lifted g (t :: s :: L) = ∑ d ∈ WP.degreeTuples g (L.length + 2),
      twoCoeff g L d * (M (2 * d 0 + 1) t * M (2 * d 1 + 1) s) := by
  rw [lifted_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [twoCoeff,oddProduct_cons,oddProduct_cons]
  change coeff g d * (M (2 * d 0 + 1) t * (M (2 * d 1 + 1) s *
    oddProduct (fun i => d i.succ.succ) L.get)) = _
  ring


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
