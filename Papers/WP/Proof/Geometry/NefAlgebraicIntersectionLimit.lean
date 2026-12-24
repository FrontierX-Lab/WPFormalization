import Papers.WP.Proof.Geometry.WeightedIntersectionForm

/-! Polynomial perturbation of true intersection numbers uses only the class algebra and its linear integral. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace WP.NefFoundations

private theorem continuous_integral_algebraPolynomial {A : Type*} [CommRing A] [Algebra ℝ A]
    (I : A →ₗ[ℝ] ℝ) (p : Polynomial A) :
    Continuous (fun t : ℝ => I (p.eval (algebraMap ℝ A t))) := by
  have hEval (t : ℝ) : I (p.eval (algebraMap ℝ A t)) =
      ∑ i ∈ p.support, I (p.coeff i) * t ^ i := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_pow, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  simp_rw [hEval]
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_id.pow i))

/-- Along a straight scalar perturbation, the mixed intersections are continuous as real-valued
functions, even when the actual class algebra is used without a topology. -/
theorem continuous_integral_mixed_algebraPerturbation {A : Type*} [CommRing A] [Algebra ℝ A]
    (I : A →ₗ[ℝ] ℝ) (a b c : A) (p q : ℕ) :
    Continuous (fun t : ℝ => I ((a + t • c) ^ p * (b + t • c) ^ q)) := by
  let F : Polynomial A :=
    (Polynomial.C a + Polynomial.X * Polynomial.C c) ^ p *
    (Polynomial.C b + Polynomial.X * Polynomial.C c) ^ q
  have hEval (t : ℝ) : F.eval (algebraMap ℝ A t) =
      (a + t • c) ^ p * (b + t • c) ^ q := by
    simp [F, Algebra.smul_def, mul_comm c]
  simpa only [hEval] using continuous_integral_algebraPolynomial I F

/-- The weighted Hodge-index inequality for positive perturbations passes to the nef
limit through the actual real intersection numbers, without equipping the class algebra
with a norm or imposing continuity on its integral. -/
theorem mixed_power_logconcavity_of_algebraic_positive_perturbations
    {V A : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [CommRing A] [Algebra ℝ A]
    (ι : V →ₗ[ℝ] A) (I : A →ₗ[ℝ] ℝ) (x y h : V) (d k : ℕ)
    (hk : 1 ≤ k) (hkd : k < d)
    (hindex : ∀ t : ℝ, 0 < t →
      sigPos (weightedIntersectionBilin ι I
        ((ι (x + t • h)) ^ (d - (k + 1)) * (ι (y + t • h)) ^ (k - 1))).toQuadraticMap ≤ 1)
    (hleft : ∀ t : ℝ, 0 < t →
      0 ≤ I ((ι (x + t • h)) ^ (d - (k - 1)) * (ι (y + t • h)) ^ (k - 1))) :
    I ((ι x) ^ (d - (k - 1)) * (ι y) ^ (k - 1)) *
      I ((ι x) ^ (d - (k + 1)) * (ι y) ^ (k + 1)) ≤
        (I ((ι x) ^ (d - k) * (ι y) ^ k)) ^ 2 := by
  let Aₜ (p q : ℕ) (t : ℝ) := I ((ι (x + t • h)) ^ p * (ι (y + t • h)) ^ q)
  have hC (p q : ℕ) : Continuous (Aₜ p q) := by
    simpa only [Aₜ, map_add, map_smul, RingHom.id_apply] using
      continuous_integral_mixed_algebraPerturbation I (ι x) (ι y) (ι h) p q
  let L (t : ℝ) := Aₜ (d - (k - 1)) (k - 1) t * Aₜ (d - (k + 1)) (k + 1) t
  let R (t : ℝ) := (Aₜ (d - k) k t) ^ 2
  have hL : Continuous L := (hC _ _).mul (hC _ _)
  have hR : Continuous R := (hC _ _).pow _
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, L t ≤ R t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mixed_power_logconcavity_of_signature ι I (x + t • h) (y + t • h) d k hk hkd
      (hindex t ht) (hleft t ht)
  have he := le_of_tendsto_of_tendsto
    (hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hbound
  simpa only [L, R, Aₜ, zero_smul, add_zero] using he

end WP.NefFoundations
