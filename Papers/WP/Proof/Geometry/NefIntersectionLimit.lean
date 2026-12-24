import Papers.WP.Proof.Geometry.WeightedIntersectionForm

/-! Passing the mixed-power inequality to a limit of positive perturbations.
The theorem is a continuity result for actual products and linear maps. It does
not prove that a divisor is nef or that its perturbation is ample. -/
noncomputable section
namespace WP.NefFoundations

open Set Filter
open scoped Topology

variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedCommRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ V]

/-- The geometric input needed for nef approximation is precisely separated:
positive index and mixed positivity of every positive perturbation. -/
theorem mixed_power_logconcavity_of_positive_perturbations
    (ι : V →L[ℝ] A) (I : A →L[ℝ] ℝ) (x y h : V) (d k : ℕ)
    (hk : 1≤k) (hkd : k<d)
    (hindex : ∀ε:ℝ,0<ε →
      sigPos (weightedIntersectionBilin ι.toLinearMap I.toLinearMap
        ((ι (x+ε • h))^(d-(k+1))*(ι (y+ε • h))^(k-1))).toQuadraticMap ≤ 1)
    (hleft : ∀ε:ℝ,0<ε →
      0≤I ((ι (x+ε • h))^(d-(k-1))*(ι (y+ε • h))^(k-1))) :
    I ((ι x)^(d-(k-1))*(ι y)^(k-1))*
      I ((ι x)^(d-(k+1))*(ι y)^(k+1)) ≤
        (I ((ι x)^(d-k)*(ι y)^k))^2 := by
  let L : ℝ → ℝ := fun ε =>
    I ((ι (x+ε • h))^(d-(k-1))*(ι (y+ε • h))^(k-1))*
      I ((ι (x+ε • h))^(d-(k+1))*(ι (y+ε • h))^(k+1))
  let R : ℝ → ℝ := fun ε =>
    (I ((ι (x+ε • h))^(d-k)*(ι (y+ε • h))^k))^2
  have hLc : Continuous L := by dsimp [L];fun_prop
  have hRc : Continuous R := by dsimp [R];fun_prop
  have hlimL : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 (L 0)) :=
    hLc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimR : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 (R 0)) :=
    hRc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ ε:ℝ in 𝓝[>] 0,L ε≤R ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mixed_power_logconcavity_of_signature ι.toLinearMap I.toLinearMap
      (x+ε • h) (y+ε • h) d k hk hkd (hindex ε hε) (hleft ε hε)
  have he := le_of_tendsto_of_tendsto hlimL hlimR hbound
  simpa only [L,R,zero_smul,add_zero] using he

end WP.NefFoundations
