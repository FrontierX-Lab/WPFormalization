import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeChernCurvature

/-! Centering the actual logarithmic derivatives removes the affine term of the
connection law. Their second moment gives the pure holomorphic curvature. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open Matrix

namespace Atlas.FramedCover

open StableReal ComplexEtale Realization

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

def centered (a : U.Sheets i z) : Mat (Model d) := U.maurer i z a + U.connection i z

theorem holPart_centered :
    let _ := U.sheetsFintype i z
    U.holPart i z =
      -(∑ a : U.Sheets i z, (U.weight i z a z.val : ℂ) • U.centered i z a ^ 2) := by
  let _ := U.sheetsFintype i z
  let ρ := fun a => (U.weight i z a z.val : ℂ)
  have he : ∑ a, ρ a = 1 := by
    unfold ρ
    rw [← Complex.ofReal_sum,(U.partition i z).self_of_nhds,Complex.ofReal_one]
  have hc : ∑ a, ρ a • U.maurer i z a = -U.connection i z := by
    rw [connection,neg_neg]
  change U.connection i z ^ 2 - (∑ a, ρ a • U.maurer i z a ^ 2) =
    -(∑ a, ρ a • (U.maurer i z a + U.connection i z) ^ 2)
  simp only [pow_two,add_mul,mul_add,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,
    ← smul_mul_assoc,← Finset.sum_mul,hc,he,one_smul,neg_mul]
  have ha := congrArg (U.connection i z * ·) hc
  rw [Finset.mul_sum,mul_neg] at ha
  simp only [mul_smul_comm,← smul_mul_assoc] at ha
  rw [ha]
  abel

variable (e : Pieces.Arrow (Joint.comparisons st)) {v : Model d} (h : v ∈ e.branch.change.source)

local notation "x" => source e h
local notation "y" => target e h
local notation "g" => Arrow.gauge (change e h)
local notation "D" => fderiv ℂ (e.branch.change : Model d → Model d) v
local notation "R" => restrict D

theorem centered_change (b : U.Sheets e.j y) :
    U.centered e.i x (U.relabel e h b) =
      (g).coeff * (R).mapMatrix (U.centered e.j y b) * (g).back := by
  rw [centered,centered,U.maurer_change e h,U.connection_change e h,map_add,mul_add,add_mul]
  abel

private theorem conjugate_square {A : Type} [Ring A] (f b : A) (hf : b * f = 1) (t : A) :
    (f * t * b) ^ 2 = f * t ^ 2 * b := by
  rw [pow_two,pow_two,← mul_assoc,← mul_assoc,mul_assoc _ b,hf,mul_one]
  simp only [mul_assoc]

theorem holPart_change :
    U.holPart e.i x = (g).coeff * (R).mapMatrix (U.holPart e.j y) * (g).back := by
  let _ := U.sheetsFintype e.i x
  let _ := U.sheetsFintype e.j y
  have hw (b) : (U.weight e.i x (U.relabel e h b) (source e h).val : ℂ) =
      (U.weight e.j y b (target e h).val : ℂ) :=
    congrArg Complex.ofReal (U.relabel_weight e h b).eq_of_nhds
  rw [U.holPart_centered,U.holPart_centered]
  dsimp only
  rw [← (U.relabel e h).sum_comp (fun a =>
    (U.weight e.i x a (source e h).val : ℂ) • U.centered e.i x a ^ 2)]
  rw [map_neg,map_sum,mul_neg,neg_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hw,U.centered_change e h,conjugate_square _ _ (g).cancel',map_smul,map_pow,
    mul_smul_comm,smul_mul_assoc]

end Atlas.FramedCover

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
