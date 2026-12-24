import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalRaw.OrbitAllCusps

noncomputable section
universe u v w z
namespace WP.V5.Stage1.CriticalRaw
open WP.External WP.Critical WP.Critical.CutGraphOrbits Finset MeasureTheory
open scoped Classical ENNReal

theorem critical_cut_raw_majorant_proved {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (k Q : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n:ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q,
      ∀ s : Finset (Orbits T S (g:=g) (n:=n)),
      ∀ B : BoundedAllocation g n Q → Prop,
      (∀ o ∈ s, B (boundedAllocation T S o)) →
      (∑ o ∈ s, ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*(∑ a ∈ (canonicalAllocations S g n).filter B, allocationGamma S a)/
          Real.Gamma (complexity g n)) := by
  obtain ⟨C,hC,G₁,hbound⟩ := cut_orbit_expectation_gamma_envelope_all_cusps G T MI k Q hk hQ A L hA hL
  refine ⟨C,hC,max G₁ 3,?_⟩
  intro g hg n hcritical S s B hB
  have hΓpos : 0 < Real.Gamma (complexity g n) := by
    apply Real.Gamma_pos_of_pos
    have hh : 0 < complexity g n := by unfold complexity;omega
    exact_mod_cast hh
  have hΓ (o : Orbits T S (g:=g) (n:=n)) :
      0 ≤ ∏ c : Fin (T.cut o.val).components,
        Real.Gamma (complexity ((T.cut o.val).genus c) ((T.cut o.val).boundaryCount c)) := by
    rw [actualGamma_eq T S o]
    exact allocationGamma_nonneg S _ (boundedAllocation_mem T S o)
  have hsum := mul_le_mul_of_nonneg_left (sum_actualGamma_le_canonical T S s B hB)
    (div_nonneg hC.le hΓpos.le)
  calc
    _ ≤ ∑ o ∈ s, ENNReal.ofReal (C*(∏ c : Fin (T.cut o.val).components,
        Real.Gamma (complexity ((T.cut o.val).genus c) ((T.cut o.val).boundaryCount c)))/
          Real.Gamma (complexity g n)) := by
      apply sum_le_sum
      intro o ho
      apply hbound g (by omega) n hcritical o.val
      simpa only [Fintype.card_fin] using Fintype.card_congr (realization T S o).vertices
    _ = ENNReal.ofReal ((C/Real.Gamma (complexity g n))*
        (∑ o ∈ s, ∏ c : Fin (T.cut o.val).components,
          Real.Gamma (complexity ((T.cut o.val).genus c) ((T.cut o.val).boundaryCount c)))) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun o _ => div_nonneg (mul_nonneg hC.le (hΓ o)) hΓpos.le)]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro o ho
      ring
    _ ≤ ENNReal.ofReal ((C/Real.Gamma (complexity g n))*
        (∑ a ∈ (canonicalAllocations S g n).filter B, allocationGamma S a)) :=
      ENNReal.ofReal_le_ofReal hsum
    _ = _ := congrArg ENNReal.ofReal (by ring)

end WP.V5.Stage1.CriticalRaw
