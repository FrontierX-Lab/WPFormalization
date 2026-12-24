import Papers.WP.Proof.HigherOrder.AsymptoticUniqueness

noncomputable section
namespace WP.V5.Spectral.CriticalCountProof
open WP.HigherOrder Filter Finset
open scoped Topology

lemma inverse_expansion_add {f h scale a b : ℕ → ℝ}
    (ha : HasInversePowerExpansion f scale a) (hb : HasInversePowerExpansion h scale b) :
    HasInversePowerExpansion (fun g => f g+h g) scale (fun j => a j+b j) := by
  intro K
  obtain ⟨Ca,hCa,Ga,ha⟩ := ha K
  obtain ⟨Cb,hCb,Gb,hb⟩ := hb K
  refine ⟨Ca+Cb,add_pos hCa hCb,max Ga Gb,?_⟩
  intro g hg
  have hA := ha g (by omega)
  have hB := hb g (by omega)
  refine ⟨hA.1,?_⟩
  rw [show (∑j∈range (K+1),(a j+b j)/scale g^j) =
    (∑j∈range (K+1),a j/scale g^j)+(∑j∈range (K+1),b j/scale g^j) by
      simp only [add_div,sum_add_distrib]]
  calc
    _ = |(f g-∑j∈range (K+1),a j/scale g^j)+(h g-∑j∈range (K+1),b j/scale g^j)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ Ca/scale g^(K+1)+Cb/scale g^(K+1) := add_le_add hA.2 hB.2
    _ = _ := by ring

lemma inverse_expansion_smul (c : ℝ) {f scale a : ℕ → ℝ}
    (ha : HasInversePowerExpansion f scale a) :
    HasInversePowerExpansion (fun g => c*f g) scale (fun j => c*a j) := by
  intro K
  obtain ⟨C,hC,G,ha⟩ := ha K
  have hpos : 0 < |c| * C+1 := by positivity
  refine ⟨|c| * C+1,hpos,G,?_⟩
  intro g hg
  have hA := ha g hg
  refine ⟨hA.1,?_⟩
  have he : (∑j∈range (K+1),c*a j/scale g^j) = c*∑j∈range (K+1),a j/scale g^j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [he,←mul_sub,abs_mul]
  calc
    _ ≤ |c| * (C/scale g^(K+1)) := mul_le_mul_of_nonneg_left hA.2 (abs_nonneg c)
    _ ≤ _ := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (pow_pos hA.1 _).le

/-- Genuine coefficient linearity follows from genuine remainder estimates
and asymptotic uniqueness; no coefficient-linearity field is postulated. -/
def expansionCoefficientLinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : ℕ → V →ₗ[ℝ] ℝ) (scale : ℕ → ℝ) (a : ℕ → V → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (ha : ∀ v,HasInversePowerExpansion (fun g => F g v) scale (fun j => a j v))
    (j : ℕ) : V →ₗ[ℝ] ℝ where
  toFun v := a j v
  map_add' v w := by
    have hsum : HasInversePowerExpansion (fun g => F g (v+w)) scale
        (fun i => a i v+a i w) := by
      simpa only [map_add] using inverse_expansion_add (ha v) (ha w)
    exact congrFun (inverse_power_expansion_unique _ _ _ _ hscale (ha (v+w)) hsum) j
  map_smul' c v := by
    have hmul : HasInversePowerExpansion (fun g => F g (c • v)) scale
        (fun i => c*a i v) := by
      simpa only [map_smul,smul_eq_mul] using inverse_expansion_smul c (ha v)
    exact congrFun (inverse_power_expansion_unique _ _ _ _ hscale (ha (c • v)) hmul) j

end WP.V5.Spectral.CriticalCountProof
