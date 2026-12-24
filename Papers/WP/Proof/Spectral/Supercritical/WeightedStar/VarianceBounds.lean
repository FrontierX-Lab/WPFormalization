import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.QuotientMass

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.SupercriticalStar
open Finset
variable {n:ℕ}

lemma weighted_moment_cauchy (m z:Fin n→ℝ)(hm:∀i,0 ≤ m i) :
    (leafMoment m z)^2 ≤ (∑i,m i)*leafMass m z := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _=>hm i) (fun i _=>mul_nonneg (hm i) (sq_nonneg _))
  intro i _
  exact le_of_eq (by ring)

lemma quotientMass_upper (m0:ℝ)(m z:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    quotientMass m0 m z ≤ leafMass m z := by
  unfold quotientMass
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (totalMass_pos m0 m h0 hm).le)

/-- The exact source lower mass factor, with the original retained physical
leaf-mass fraction rho. No spectral or variational estimate is a premise. -/
lemma quotientMass_lower (m0:ℝ)(m z:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    (1-leafFraction m0 m)*leafMass m z ≤ quotientMass m0 m z := by
  have hM:=totalMass_pos m0 m h0 hm
  have h:=div_le_div_of_nonneg_right (weighted_moment_cauchy m z hm) hM.le
  dsimp [leafFraction,quotientMass]
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith only [h]

lemma leafMass_pos (m z:Fin n→ℝ)(hm:∀i,0 < m i)(hz:z≠0) : 0 < leafMass m z := by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hz
  apply sum_pos'
  · intro j _
    exact mul_nonneg (hm j).le (sq_nonneg _)
  · exact ⟨i,mem_univ _,mul_pos (hm i) (sq_pos_of_ne_zero hi)⟩

lemma quotientMass_pos (m0:ℝ)(m z:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 < m i)(hz:z≠0) :
    0 < quotientMass m0 m z :=
  (mul_pos (sub_pos.mpr (leafFraction_lt_one m0 m h0 (fun i=>(hm i).le)))
    (leafMass_pos m z hm hz)).trans_le (quotientMass_lower m0 m z h0 (fun i=>(hm i).le))

lemma meanZero_eq_centered (m0:ℝ)(m:Fin n→ℝ)(a:Option (Fin n)→ℝ)
    (hM:totalMass m0 m≠0)(ha:m0*a none+∑i,m i*a (some i)=0) :
    a=centeredValue m0 m (fun i=>a (some i)-a none) := by
  have he:leafMoment m (fun i=>a (some i)-a none)=-(totalMass m0 m)*a none := by
    simp only [leafMoment,mul_sub,sum_sub_distrib,←sum_mul,totalMass]
    nlinarith only [ha]
  funext v
  cases v with
  | none => simp only [centeredValue,he];field_simp
  | some i => simp only [centeredValue,he];field_simp;ring

end WP.V5.Spectral.SupercriticalStar
