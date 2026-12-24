import Papers.WP.Proof.Spectral.Huang.Polynomial.OrbitalLinear
import Papers.WP.Proof.Spectral.Huang.RecordSource.FillingCutoffIndependence

/-! Direct integrated consequences of the exact orbital disintegration. -/
noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.CriticalCountProof Finset MeasureTheory

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  {f : ℝ → ℝ} {T U B : ℝ} {g n : ℕ}

private theorem carrier_summand_extend (g n h a k : ℕ) (hs : Stable h (a + k))
    (hf : HuangTest f T B) (hTU : T ≤ U) :
    huangCarrierIntegral G A.bordered g n h a k hs f T =
      huangCarrierIntegral G A.bordered g n h a k hs f U := by
  unfold huangCarrierIntegral
  congr 1
  apply sum_congr rfl
  intro p _
  apply integral_congr_ae
  exact ae_of_all _ fun y =>
    congrArg (fun z => z * actualCarrierKernel G p g n h a (p.slotLengths y))
      (carrier_fibre_cutoff_mono G A.bordered h a k hs (p.slotLengths y) f hTU hf.2.2.2.2.2)

/-- Enlarging the test cutoff leaves the full measured orbital unchanged.
The newly introduced Euler complexities therefore sum to zero, for signed
tests as well as positive tests. -/
theorem integrated_carrier_excess (hg : 3 ≤ g) (hf : HuangTest f T B) (hTU : T ≤ U)
    (hU : U < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2)) :
    ∑ q : HuangCarrierTypes U with
        ⌊2 * T / Real.pi⌋₊ < carrierComplexity q.val.1 q.val.2.1 q.val.2.2,
      huangCarrierIntegral G A.bordered g n q.val.1 q.val.2.1 q.val.2.2
        q.property.2.1 f T = 0 := by
  classical
  let moveType {V W : ℝ} (q : HuangCarrierTypes W)
      (hm : carrierComplexity q.val.1 q.val.2.1 q.val.2.2 ≤ ⌊2 * V / Real.pi⌋₊) :
      HuangCarrierTypes V := by
    have h := hm
    unfold carrierComplexity at h
    exact ⟨(⟨q.val.1, by omega⟩, ⟨q.val.2.1, by omega⟩, ⟨q.val.2.2, by omega⟩),
      q.property.1, q.property.2.1, hm⟩
  have hR : HuangTest f U B :=
    ⟨hf.1.trans hTU, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
      fun x hx => hf.2.2.2.2.2 x (hTU.trans_lt hx)⟩
  have he := orbital_expectation_cutoff_mono G H g n f T U hTU hf.2.2.2.2.2
  rw [A.exact_orbital_formula g n hg f T B hf (hTU.trans_lt hU),
    A.exact_orbital_formula g n hg f U B hR hU] at he
  have heq := add_left_cancel he
  let small (q : HuangCarrierTypes U) :=
    carrierComplexity q.val.1 q.val.2.1 q.val.2.2 ≤ ⌊2 * T / Real.pi⌋₊
  let term (q : HuangCarrierTypes U) :=
    huangCarrierIntegral G A.bordered g n q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 f T
  have hh : ⌊2 * T / Real.pi⌋₊ ≤ ⌊2 * U / Real.pi⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le)
  have hs : ∑ q ∈ univ.filter small, term q = ∑ q, term q := by
    refine Eq.trans ?_ (heq.trans ?_)
    · apply sum_bij (fun q hq => moveType (V := T) q (mem_filter.mp hq).2)
      · exact fun _ _ => mem_univ _
      · intro q hq r hr e
        apply Subtype.ext
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · exact congrArg (fun z : HuangCarrierTypes T => (z.val.1 : ℕ)) e
        · exact congrArg (fun z : HuangCarrierTypes T => (z.val.2.1 : ℕ)) e
        · exact congrArg (fun z : HuangCarrierTypes T => (z.val.2.2 : ℕ)) e
      · intro q _
        refine ⟨moveType (V := U) q (q.property.2.2.trans hh),
          mem_filter.mpr ⟨mem_univ _, q.property.2.2⟩, ?_⟩
        rfl
      · exact fun _ _ => rfl
    · exact sum_congr rfl fun q _ =>
        (carrier_summand_extend G H A g n _ _ _ q.property.2.1 hf hTU).symm
  have e := sum_filter_add_sum_filter_not univ small term
  rw [hs, add_eq_left] at e
  simpa only [small, not_le, term] using e

end WP.V5.Spectral.RecordsProof
