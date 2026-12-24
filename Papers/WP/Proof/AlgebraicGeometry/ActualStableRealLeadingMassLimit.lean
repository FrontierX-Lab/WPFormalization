import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMassIdentity

/-! Only rows in the top degree survive the rescaling of a nonempty boundary list. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

namespace MassIdentity

theorem sheet_limit (h : MassIdentity) (g : ℕ) (L : List ℝ) (hn : 0 < L.length)
    (hL : ∀ x ∈ L, 0 ≤ x) :
    Tendsto (fun r => sheet g r L) atTop (𝓝 (W g L)) := by
  by_cases hs : WP.Stable g L.length
  · rw [W,rows,Finset.sum_image List.ofFn_injective.injOn]
    refine Tendsto.congr' (f₁ := fun r => ∑ d ∈ WP.degreeTuples g L.length,
      piece g d r * block (List.ofFn d) L)
      ((eventually_ge_atTop 2).mono fun r hr => (sheet_eq h g _ r hr L rfl hn hL).symm) ?_
    refine tendsto_finsetSum _ fun d hd => Tendsto.mul_const _ ?_
    rcases ((WP.mem_degreeTuples_iff _ _ _).mp hd).lt_or_eq with hlt|he
    · rw [lower hs d hlt.ne]
      let b := 2 * (WP.dimension g L.length - ∑ i, d i)
      have hb : 0 < b := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hlt)
      let z := geometricBracket (cohomologyData g L.length) d / 4 ^ (∑ i, d i)
      change Tendsto (fun r : ℝ => z / r ^ b) atTop (𝓝 0)
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (n := b) hb.ne')).const_mul z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with t
    simp only [piece,top hs d he,he,Nat.sub_self,mul_zero,pow_zero,div_one,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (show (4 : ℝ) ≠ 0 by norm_num))]
  unfold WP.Stable at hs
  simp only [sheet,hs,↓reduceIte,W_unstable g L hs]
  exact tendsto_const_nhds

end MassIdentity

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
