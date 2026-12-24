import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.ScalarCoefficients

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.SupercriticalStar
open Finset
open scoped InnerProductSpace
variable {n:ℕ}

abbrev LeafSpace (n:ℕ) := EuclideanSpace ℝ (Fin n)

def massDirection (m:Fin n→ℝ) : LeafSpace n := WithLp.toLp 2 (fun i=>Real.sqrt (m i))

def rankShift (v:LeafSpace n)(c:ℝ) : LeafSpace n→ₗ[ℝ]LeafSpace n :=
  LinearMap.id+c • (InnerProductSpace.rankOne ℝ v v).toLinearMap

lemma rankShift_apply (v x:LeafSpace n)(c:ℝ) : rankShift v c x=x+(c*inner ℝ v x) • v := by
  simp only [rankShift,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe,InnerProductSpace.rankOne_apply,smul_smul]

lemma massDirection_norm_sq (m:Fin n→ℝ)(hm:∀i,0 ≤ m i) :
    ‖massDirection m‖^2=∑i,m i := by
  rw [EuclideanSpace.norm_sq_eq]
  apply sum_congr rfl
  intro i _
  simp only [massDirection,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  exact Real.sq_sqrt (hm i)

lemma rankShift_comp (v x:LeafSpace n)(a b:ℝ) :
    rankShift v a (rankShift v b x)=rankShift v (a+b+a*b*‖v‖^2) x := by
  simp only [rankShift_apply,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq]
  module

lemma rankShift_norm_sq (v x:LeafSpace n)(a:ℝ) :
    ‖rankShift v a x‖^2=‖x‖^2+(2*a+a^2*‖v‖^2)*(inner ℝ v x)^2 := by
  rw [rankShift_apply,norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_right]
  rw [real_inner_comm x v]
  ring

/-- Explicit square root of the genuine quotient mass matrix. -/
def massSqrt (m0:ℝ)(m:Fin n→ℝ) : LeafSpace n→ₗ[ℝ]LeafSpace n :=
  rankShift (massDirection m) (-massSqrtCoefficient m0 m)
/-- Its explicit inverse; no choice of a desired spectral identification. -/
def massInvSqrt (m0:ℝ)(m:Fin n→ℝ) : LeafSpace n→ₗ[ℝ]LeafSpace n :=
  rankShift (massDirection m) (massInvSqrtCoefficient m0 m)

lemma massSqrt_massInvSqrt (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i)(x:LeafSpace n) :
    massSqrt m0 m (massInvSqrt m0 m x)=x := by
  unfold massSqrt massInvSqrt
  rw [rankShift_comp,massDirection_norm_sq m hm]
  have he:=massInvSqrtCoefficient_identity m0 m h0 hm
  have hz:-massSqrtCoefficient m0 m+massInvSqrtCoefficient m0 m+
      (-massSqrtCoefficient m0 m)*massInvSqrtCoefficient m0 m*(∑i,m i)=0:=by linarith only [he]
  rw [hz,rankShift_apply]
  simp only [zero_mul,zero_smul,add_zero]

lemma massInvSqrt_massSqrt (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i)(x:LeafSpace n) :
    massInvSqrt m0 m (massSqrt m0 m x)=x := by
  unfold massSqrt massInvSqrt
  rw [rankShift_comp,massDirection_norm_sq m hm]
  have he:=massInvSqrtCoefficient_identity m0 m h0 hm
  have hz:massInvSqrtCoefficient m0 m-massSqrtCoefficient m0 m+
      massInvSqrtCoefficient m0 m*(-massSqrtCoefficient m0 m)*(∑i,m i)=0:=by nlinarith only [he]
  rw [show massInvSqrtCoefficient m0 m+-massSqrtCoefficient m0 m+
    massInvSqrtCoefficient m0 m*(-massSqrtCoefficient m0 m)*(∑i,m i)=0 by linarith only [hz],rankShift_apply]
  simp only [zero_mul,zero_smul,add_zero]

lemma massSqrt_norm_sq (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i)(x:LeafSpace n) :
    ‖massSqrt m0 m x‖^2=‖x‖^2-(inner ℝ (massDirection m) x)^2/totalMass m0 m := by
  rw [massSqrt,rankShift_norm_sq,massDirection_norm_sq m hm]
  have he:=massSqrtCoefficient_identity m0 m h0 hm
  rw [show 2*(-massSqrtCoefficient m0 m)+(-massSqrtCoefficient m0 m)^2*(∑i,m i)=
    -(totalMass m0 m)⁻¹ by nlinarith only [he]]
  ring

end WP.V5.Spectral.SupercriticalStar
