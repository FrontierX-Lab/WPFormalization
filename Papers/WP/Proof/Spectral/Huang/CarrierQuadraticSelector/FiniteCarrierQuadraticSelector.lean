import Papers.WP.Proof.Spectral.Huang.CarrierQuadraticSelector.CarrierBinomialSecondDifference
import Papers.WP.Proof.Spectral.Huang.Nonsimple.NonsimpleOrbitalExpansion

noncomputable section
universe u v w
namespace WP.V5.Spectral.CarrierQuadraticSelectorProof
open WP WP.External WP.V5.Spectral.RetainedProof Finset

/-- The literal original bounded carrier-type index, when its source support
cutoff admits complexity1. All three finite slot bounds are proved. -/
def quadraticCarrierType (T:ℝ)(hcut:1 ≤ ⌊2*T/Real.pi⌋₊) : HuangCarrierTypes T :=
  ⟨(⟨0,by omega⟩,⟨2,by omega⟩,⟨1,by omega⟩),by change 1 ≤ 1;omega,by change Stable 0 (2+1);decide,by
    change 1 ≤ ⌊2*T/Real.pi⌋₊
    exact hcut⟩

lemma quadratic_carrier_type_unique (T:ℝ)(hcut:1 ≤ ⌊2*T/Real.pi⌋₊)
    (q:HuangCarrierTypes T)(hq:(q.val.1:ℕ)=0 ∧ (q.val.2.1:ℕ)=2 ∧ (q.val.2.2:ℕ)=1) :
    q=quadraticCarrierType T hcut := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext;exact hq.1
  · apply Prod.ext
    · apply Fin.ext;exact hq.2.1
    · apply Fin.ext;exact hq.2.2

/-- The ENTIRE original finite carrier-type sum selects precisely its native
(0,2,1) coefficient. The support cutoff indicator is kept literal here; no
intrinsic support theorem or critical/model conclusion is an input. -/
theorem nonsimple_first_quadratic_selector {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (R:ℕ)(f:ℝ→ℝ)(T:ℝ) :
    actualNonsimpleCoefficient G A 2 R 1 f T-
      2*actualNonsimpleCoefficient G A 1 R 1 f T+
        actualNonsimpleCoefficient G A 0 R 1 f T=
      if 1 ≤ ⌊2*T/Real.pi⌋₊ then
        actualCarrierCoefficient G A 0 2 1 (by decide) 2 R 1 f T else 0 := by
  classical
  unfold actualNonsimpleCoefficient
  rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  calc
    _ = ∑q:HuangCarrierTypes T,
        if (q.val.1:ℕ)=0 ∧ (q.val.2.1:ℕ)=2 ∧ (q.val.2.2:ℕ)=1 then
          actualCarrierCoefficient G A q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 2 R 1 f T else 0 := by
      apply sum_congr rfl
      intro q _hq
      exact carrier_first_quadratic_type_selector G A q.val.1 q.val.2.1 q.val.2.2
        q.property.1 q.property.2.1 R f T
    _ = _ := by
      by_cases hcut:1 ≤ ⌊2*T/Real.pi⌋₊
      · rw [ite_eq_left hcut]
        rw [sum_eq_single (quadraticCarrierType T hcut)]
        · have hq : ((quadraticCarrierType T hcut).val.1:ℕ)=0 ∧
              ((quadraticCarrierType T hcut).val.2.1:ℕ)=2 ∧
                ((quadraticCarrierType T hcut).val.2.2:ℕ)=1 := ⟨rfl,rfl,rfl⟩
          rw [ite_eq_left hq]
          rfl
        · intro q _hq hne
          rw [ite_eq_right]
          intro hq
          exact hne (quadratic_carrier_type_unique T hcut q hq)
        · intro hnot
          exact False.elim (hnot (mem_univ _))
      · rw [ite_eq_right hcut]
        apply sum_eq_zero
        intro q _hq
        rw [ite_eq_right]
        intro hq
        have hb:=q.property.2.2
        rw [hq.1,hq.2.1,hq.2.2] at hb
        change 1 ≤ ⌊2*T/Real.pi⌋₊ at hb
        exact hcut hb

end WP.V5.Spectral.CarrierQuadraticSelectorProof
