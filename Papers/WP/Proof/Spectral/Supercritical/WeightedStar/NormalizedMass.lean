import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.RankOneCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.SupercriticalStar
open Finset
open scoped InnerProductSpace
variable {n:ℕ}

def normalizeLeaves (m z:Fin n→ℝ) : LeafSpace n :=
  WithLp.toLp 2 (fun i=>Real.sqrt (m i)*z i)
def denormalizeLeaves (m:Fin n→ℝ)(x:LeafSpace n) : Fin n→ℝ :=
  fun i=>x i/Real.sqrt (m i)

lemma normalizeLeaves_norm_sq (m z:Fin n→ℝ)(hm:∀i,0 ≤ m i) :
    ‖normalizeLeaves m z‖^2=leafMass m z := by
  rw [EuclideanSpace.norm_sq_eq]
  apply sum_congr rfl
  intro i _
  simp only [normalizeLeaves,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,mul_pow,
    Real.sq_sqrt (hm i)]

lemma normalizeLeaves_inner (m z:Fin n→ℝ)(hm:∀i,0 ≤ m i) :
    inner ℝ (massDirection m) (normalizeLeaves m z)=leafMoment m z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial,massDirection,normalizeLeaves,PiLp.toLp_apply]
  apply sum_congr rfl
  intro i _
  calc
    _ = (Real.sqrt (m i))^2*z i := by ring
    _ = _ := by rw [Real.sq_sqrt (hm i)]

lemma normalize_denormalize (m:Fin n→ℝ)(hm:∀i,0 < m i)(x:LeafSpace n) :
    normalizeLeaves m (denormalizeLeaves m x)=x := by
  apply PiLp.ext
  intro i
  change Real.sqrt (m i)*(x i/Real.sqrt (m i))=x i
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hm i)).ne'

lemma massSqrt_normalized_mass (m0:ℝ)(m z:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    ‖massSqrt m0 m (normalizeLeaves m z)‖^2=quotientMass m0 m z := by
  rw [massSqrt_norm_sq m0 m h0 hm,normalizeLeaves_norm_sq m z hm,normalizeLeaves_inner m z hm]
  rfl

lemma massSqrt_norm_upper (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i)(x:LeafSpace n) :
    ‖massSqrt m0 m x‖^2 ≤ ‖x‖^2 := by
  rw [massSqrt_norm_sq m0 m h0 hm]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (totalMass_pos m0 m h0 hm).le)

lemma massSqrt_norm_lower (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 < m i)(x:LeafSpace n) :
    (1-leafFraction m0 m)*‖x‖^2 ≤ ‖massSqrt m0 m x‖^2 := by
  rw [←normalize_denormalize m hm x,massSqrt_normalized_mass m0 m _ h0 (fun i=>(hm i).le),
    normalizeLeaves_norm_sq m _ (fun i=>(hm i).le)]
  exact quotientMass_lower m0 m _ h0 (fun i=>(hm i).le)

lemma massInvSqrt_norm_expands (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i)(x:LeafSpace n) :
    ‖x‖^2 ≤ ‖massInvSqrt m0 m x‖^2 := by
  simpa only [massSqrt_massInvSqrt m0 m h0 hm x] using
    massSqrt_norm_upper m0 m h0 hm (massInvSqrt m0 m x)

end WP.V5.Spectral.SupercriticalStar
