import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.VarianceBounds

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.SupercriticalStar
open Finset
variable {n:ℕ}

/-- Square root of the retained root-mass fraction, not a new geometric field. -/
def rootFractionSqrt (m0:ℝ)(m:Fin n→ℝ) : ℝ := Real.sqrt (m0/totalMass m0 m)
def massSqrtCoefficient (m0:ℝ)(m:Fin n→ℝ) : ℝ :=
  (totalMass m0 m*(1+rootFractionSqrt m0 m))⁻¹
def massInvSqrtCoefficient (m0:ℝ)(m:Fin n→ℝ) : ℝ :=
  (totalMass m0 m*rootFractionSqrt m0 m*(1+rootFractionSqrt m0 m))⁻¹

lemma rootFractionSqrt_pos (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    0 < rootFractionSqrt m0 m := Real.sqrt_pos.mpr (div_pos h0 (totalMass_pos m0 m h0 hm))

lemma rootFractionSqrt_sq (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    (rootFractionSqrt m0 m)^2=1-leafFraction m0 m := by
  rw [rootFractionSqrt,Real.sq_sqrt (div_nonneg h0.le (totalMass_pos m0 m h0 hm).le)]
  have hM:totalMass m0 m≠0:=(totalMass_pos m0 m h0 hm).ne'
  unfold leafFraction
  field_simp
  unfold totalMass
  ring

lemma rootFractionSqrt_sq_mul (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    totalMass m0 m*(rootFractionSqrt m0 m)^2=m0 := by
  rw [rootFractionSqrt,Real.sq_sqrt (div_nonneg h0.le (totalMass_pos m0 m h0 hm).le)]
  exact mul_div_cancel₀ _ (totalMass_pos m0 m h0 hm).ne'

lemma massSqrtCoefficient_identity (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    2*massSqrtCoefficient m0 m-(massSqrtCoefficient m0 m)^2*(∑i,m i)=
      (totalMass m0 m)⁻¹ := by
  have hM:totalMass m0 m≠0:=(totalMass_pos m0 m h0 hm).ne'
  have hs:1+rootFractionSqrt m0 m≠0:=ne_of_gt (by linarith [rootFractionSqrt_pos m0 m h0 hm])
  have he:=rootFractionSqrt_sq_mul m0 m h0 hm
  unfold massSqrtCoefficient
  field_simp
  dsimp [totalMass] at he ⊢
  nlinarith only [he]

lemma massInvSqrtCoefficient_identity (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    massInvSqrtCoefficient m0 m-massSqrtCoefficient m0 m-
      massSqrtCoefficient m0 m*massInvSqrtCoefficient m0 m*(∑i,m i)=0 := by
  have hM:totalMass m0 m≠0:=(totalMass_pos m0 m h0 hm).ne'
  have hs:rootFractionSqrt m0 m≠0:=(rootFractionSqrt_pos m0 m h0 hm).ne'
  have h1:1+rootFractionSqrt m0 m≠0:=ne_of_gt (by linarith [rootFractionSqrt_pos m0 m h0 hm])
  have he:=rootFractionSqrt_sq_mul m0 m h0 hm
  unfold massSqrtCoefficient massInvSqrtCoefficient
  field_simp
  dsimp [totalMass] at he ⊢
  nlinarith only [he]

end WP.V5.Spectral.SupercriticalStar
