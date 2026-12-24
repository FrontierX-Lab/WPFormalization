import Papers.WP.Proof.Spectral.NormalWeakH1.DensityProof

/-! Smooth compact-normal H¹ density on the original measured carrier. -/

namespace WP.Geometry.Classical

theorem compact_normal_weak_h1_density : WP.V5.Spectral.NormalWeakH1.CompactWeakH1DensityTarget :=
  WP.V5.Spectral.NormalWeakH1.compactWeakH1Density_of_uniform_sq_approximation
    (fun X _ _ G f dx dy h ε hε ↦
      WP.V5.Spectral.NormalWeakH1.exists_compact_normal_uniform_sq_approximation
        X G.toConformalRealization f dx dy h ε hε)

end WP.Geometry.Classical
