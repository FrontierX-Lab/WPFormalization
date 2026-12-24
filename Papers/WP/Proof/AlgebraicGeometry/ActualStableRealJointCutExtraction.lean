import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCoeffLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingExtraction

/-! Recover every compact intersection coefficient on the positive orthant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting

variable {g n : ℕ} {f k : List ℝ → ℝ}

theorem oddProduct_block (e : Fin n → ℕ) (L : Fin n → ℝ) :
    oddProduct e L = block (List.ofFn e) (List.ofFn L) := by
  rw [block_ofFn]
  rfl

theorem lifted_blocks (g : ℕ) (L : List ℝ) :
    lifted g L =
      ∑ e ∈ WP.degreeTuples g L.length, coeff g e * block (List.ofFn e) L := by
  rw [lifted_sum]
  simp_rw [oddProduct_block, List.ofFn_get]

theorem extract_divided (d : List ℕ) (e : Fin d.length → ℕ) :
    extract d (block (List.ofFn e)) = if e = d.get then 1 else 0 := by
  rw [extract_block _ _ List.length_ofFn]
  have h : List.ofFn e = d ↔ e = d.get := by
    rw [← List.ofFn_injective.eq_iff (a := e) (b := d.get), List.ofFn_get]
  simp only [h]

theorem coeff_missing {e : Fin n → ℕ} (he : e ∉ WP.degreeTuples g n) :
    coeff g e = 0 := by
  rw [WP.mem_degreeTuples_iff] at he
  simp [coeff, he]

theorem extract_lifted (g : ℕ) (d : List ℕ) :
    extract d (lifted g) = coeff g d.get := by
  let I := WP.degreeTuples g d.length
  let F (e : Fin d.length → ℕ) (L : List ℝ) := coeff g e * block (List.ofFn e) L
  have he := extract_congr d (f := lifted g) (a := fun L => ∑ e ∈ I, F e L)
    (fun L h _ => by rw [lifted_blocks, h])
  rw [he, extract_sum d I F, Finset.sum_eq_single d.get]
  · simp [F, extract_const, extract_block d d rfl]
  · intro e _ he
    simp [F, extract_const, extract_divided, he]
  · intro he
    simp only [F, coeff_missing he, zero_mul]
    exact (extract d).map_zero

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
