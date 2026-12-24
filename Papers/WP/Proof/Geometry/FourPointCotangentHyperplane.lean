import Papers.WP.Proof.Geometry.FourPointCotangentHyperplaneLocal

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Bundle Set Topology
open ProjectiveLineBundle
open scoped Manifold ContDiff

/-- The actual marked cotangent fiber is identified linearly with the actual hyperplane fiber
over the same projective point. Compatibility proves independence of the chosen base patch. -/
def markedCotangentHyperplaneFiberEquiv (a : Fin 4) (b : PLine) :
    MarkedCotangent a b ≃L[ℂ] HyperplaneFiber b :=
  AnalyticBundleGluing.fiberEquiv (𝕜 := ℂ) (E₁ := MarkedCotangent a) (E₂ := HyperplaneFiber)
    markedHyperplaneDomain markedHyperplaneDomain_cover
    (markedHyperplaneLocalEquiv a) b

theorem markedCotangentHyperplaneFiberEquiv_local (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ markedHyperplaneDomain i) :
    markedCotangentHyperplaneFiberEquiv a b = markedHyperplaneLocalEquiv a i b hb := by
  unfold markedCotangentHyperplaneFiberEquiv AnalyticBundleGluing.fiberEquiv
  exact markedHyperplaneLocalEquiv_compatible a _ i b _ hb

def markedCotangentHyperplaneEquiv (a : Fin 4) : MarkedCotangentTotal a ≃ HyperplaneTotal :=
  AnalyticBundleGluing.scalarAtlasEquiv markedHyperplaneDomain markedHyperplaneDomain_cover
    (markedCotangentTrivialization a) (fun i => hyperplaneTrivialization (markedHyperplaneChart i))
    (markedHyperplaneDomain_source a) markedHyperplaneDomain_target
    (markedHyperplaneGauge a) (markedHyperplaneGauge_ne_zero a)

theorem markedCotangentHyperplaneEquiv_apply (a : Fin 4) (b : PLine) (α : MarkedCotangent a b) :
    markedCotangentHyperplaneEquiv a ⟨b,α⟩ = ⟨b,markedCotangentHyperplaneFiberEquiv a b α⟩ := rfl

theorem markedCotangentHyperplaneEquiv_analytic (a : Fin 4) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (markedCotangentHyperplaneEquiv a) :=
  AnalyticBundleGluing.scalarAtlasEquiv_contMDiff 𝓘(ℂ) markedHyperplaneDomain
    markedHyperplaneDomain_cover markedHyperplaneDomain_open
    (markedCotangentTrivialization a) (fun i => hyperplaneTrivialization (markedHyperplaneChart i))
    (markedHyperplaneDomain_source a) markedHyperplaneDomain_target
    (markedHyperplaneGauge a) (markedHyperplaneGauge_ne_zero a)
    (markedHyperplaneGauge_analyticOn a) (markedHyperplaneLocalEquiv_compatible a)

theorem markedCotangentHyperplaneEquiv_symm_analytic (a : Fin 4) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (markedCotangentHyperplaneEquiv a).symm :=
  AnalyticBundleGluing.scalarAtlasEquiv_symm_contMDiff 𝓘(ℂ) markedHyperplaneDomain
    markedHyperplaneDomain_cover markedHyperplaneDomain_open
    (markedCotangentTrivialization a) (fun i => hyperplaneTrivialization (markedHyperplaneChart i))
    (markedHyperplaneDomain_source a) markedHyperplaneDomain_target
    (markedHyperplaneGauge a) (markedHyperplaneGauge_ne_zero a)
    (markedHyperplaneGauge_analyticOn a) (markedHyperplaneLocalEquiv_compatible a)

/-- A base-preserving, fiberwise complex-linear, bidirectionally analytic homeomorphism between
the actual marked cotangent bundle and the actual dual tautological bundle O(1). -/
def markedCotangentHyperplaneHomeomorph (a : Fin 4) : MarkedCotangentTotal a ≃ₜ HyperplaneTotal where
  toEquiv := markedCotangentHyperplaneEquiv a
  continuous_toFun := (markedCotangentHyperplaneEquiv_analytic a).continuous
  continuous_invFun := (markedCotangentHyperplaneEquiv_symm_analytic a).continuous

theorem markedCotangentHyperplaneHomeomorph_proj (a : Fin 4) (p : MarkedCotangentTotal a) :
    (markedCotangentHyperplaneHomeomorph a p).proj = p.proj := rfl

theorem markedCotangentHyperplaneHomeomorph_symm_proj (a : Fin 4) (p : HyperplaneTotal) :
    ((markedCotangentHyperplaneHomeomorph a).symm p).proj = p.proj := rfl

theorem markedCotangentHyperplaneHomeomorph_fiber (a : Fin 4) (b : PLine) (α : MarkedCotangent a b) :
    markedCotangentHyperplaneHomeomorph a ⟨b,α⟩ =
      ⟨b,markedCotangentHyperplaneFiberEquiv a b α⟩ := rfl

theorem markedCotangentHyperplaneHomeomorph_analytic (a : Fin 4) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (markedCotangentHyperplaneHomeomorph a) := markedCotangentHyperplaneEquiv_analytic a

theorem markedCotangentHyperplaneHomeomorph_symm_analytic (a : Fin 4) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (markedCotangentHyperplaneHomeomorph a).symm := markedCotangentHyperplaneEquiv_symm_analytic a

theorem markedCotangentHyperplane_coordinate (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ markedHyperplaneDomain i) (α : MarkedCotangent a b) :
    hyperplaneFiberEquiv (markedHyperplaneChart i) b (markedHyperplaneChart_source i b hb)
      (markedCotangentHyperplaneFiberEquiv a b α) =
      markedHyperplaneGauge a i b * markedCotangentCoordinateAt a i b hb α := by
  rw [markedCotangentHyperplaneFiberEquiv_local a i b hb]
  exact markedHyperplaneLocalEquiv_coordinate a i b hb α

end WP.Geometry.ProjectiveNodal
