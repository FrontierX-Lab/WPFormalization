import Papers.WP.Proof.Local.RootedOrbitLinear.Length

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
universe u v w z
namespace WP.V5.Stage1.RootedOrbitLinear
open Set MeasureTheory WP.External WP.Critical WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Stage1.CarrierCount
open scoped Classical ENNReal BigOperators

/-- The complete finite original cut-order sum, including r=0 and its
literal inverse r!, has ONE O(g) constant. All actual cut classes and ALL
eligible roots remain summed over, with the original orientation index. -/
theorem actual_all_orders_positive_compact_linear
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (M : ℕ) (W ell U : ℝ) (hW : 0≤W) (hell : 0<ell) (hLU : ell≤U) :
    ∃ (C : ℝ) (N0 : ℕ),0<C ∧ 2≤N0 ∧ ∀g n : ℕ,
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U →
      (∑r∈Finset.range (M+3),(r.factorial : ℝ≥0∞)⁻¹ *
        ∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
            (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
              ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n))*
                ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)≤ENNReal.ofReal (C*(g : ℝ)) := by
  classical
  have family (r : Fin (M+3)) := actual_ordered_root_length_positive_compact_linear P G H T
    r.val M W ell U hW hell hLU
  choose Cs Ns hCs hNs bounds using family
  let C : ℝ := 1+∑r : Fin (M+3),Cs r
  let N0 : ℕ := 2+∑r : Fin (M+3),Ns r
  have hC : 0<C := by
    have hh := Finset.sum_nonneg (fun r (_ : r∈Finset.univ) => (hCs r).le)
    dsimp only [C];linarith
  refine ⟨C,N0,hC,by dsimp only [N0];omega,?_⟩
  intro g n hg hd
  rw [←Fin.sum_univ_eq_sum_range]
  have hp (r : Fin (M+3)) :
      (r.val.factorial : ℝ≥0∞)⁻¹ *
        (∑o : T.Orbit g n r.val,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          ∫⁻x : PositiveLengths r.val in {x | ∀e,x.val e≤W},
            (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
              ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n))*
                ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)≤ENNReal.ofReal (Cs r*(g : ℝ)) := by
    have hgr : Ns r≤g := by
      have hh := Finset.single_le_sum (f:=fun r : Fin (M+3) =>Ns r)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      dsimp only [N0] at hg;omega
    have hf : (r.val.factorial : ℝ≥0∞)⁻¹≤1 := by
      apply ENNReal.inv_le_one.mpr
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos r.val)
    exact ((mul_le_mul' hf le_rfl).trans_eq (one_mul _)).trans (bounds r g n hgr hd)
  calc
    _ ≤ ∑r : Fin (M+3),ENNReal.ofReal (Cs r*(g : ℝ)) := Finset.sum_le_sum (fun r _ => hp r)
    _ = ENNReal.ofReal ((∑r : Fin (M+3),Cs r)*(g : ℝ)) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (hCs r).le (Nat.cast_nonneg g)),
        Finset.sum_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg g)
      dsimp only [C];linarith

end WP.V5.Stage1.RootedOrbitLinear
