import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointWeights

/-! The complete one-point degree row in genus two has just three pure inputs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

def row (a b c : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 14*c - 38*b + 11*a
  | 1 => 5*c - 12*b + 3*a
  | 2 => c - b
  | 3 => b
  | _ => a

theorem exact_row (ψ : List ℤ → ℝ)
    (hs : ∀ d : List ℤ, ψ (0 :: d) =
      ∑ j ∈ Finset.range d.length, ψ (d.set j (d[j]! - 1)))
    (hd : ∀ d : List ℤ, ψ (1 :: d) = (2 + (d.length : ℝ)) * ψ d)
    (hp : ∀ a b : List ℤ, a.Perm b → ψ a = ψ b) (k : ℕ) (hk : k ≤ 4) :
    ((4-k).factorial : ℝ) * weightedBackground ψ (4-k) =
      row (ψ [4]) (ψ [2,3]) (ψ [2,2,2]) k := by
  have h32 : ψ [3,2] = ψ [2,3] := hp _ _ (by decide)
  have h21 : ψ [2,1,3] = ψ [1,2,3] := hp _ _ (by decide)
  have h211 : ψ [2,1,2,2] = ψ [1,2,2,2] := hp _ _ (by decide)
  have h221 : ψ [2,2,1,2] = ψ [1,2,2,2] := hp _ _ (by decide)
  have h222 : ψ [2,2,2,1] = ψ [1,2,2,2] := hp _ _ (by decide)
  interval_cases k
  · change (4 : ℕ).factorial * weightedBackground ψ 4 = _
    rw [weight_4, hs, hs, hs, hs, hs]
    norm_num [Finset.sum_range_succ, row, h32, h21, h211, h221, h222, hd]
    ring
  · change (3 : ℕ).factorial * weightedBackground ψ 3 = _
    rw [weight_3, hd, hd, hd]
    norm_num [row]
    ring
  · exact weight_2 ψ
  · exact (weight_1 ψ).trans h32
  · exact weight_0 ψ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
