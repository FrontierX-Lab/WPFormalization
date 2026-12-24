import Papers.WP.Proof.Geometry.FourPointHyperplaneCompatibility
import Papers.WP.Proof.Geometry.AnalyticScalarBundleAssembly

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Bundle Set Topology
open ProjectiveLineBundle
open scoped Manifold ContDiff

def markedHyperplaneDomain (i : Fin 3) : Set PLine := range (basePatch i)

theorem markedHyperplaneDomain_cover (b : PLine) : ∃ i, b ∈ markedHyperplaneDomain i :=
  basePatch_cover b

theorem markedHyperplaneDomain_open (i : Fin 3) : IsOpen (markedHyperplaneDomain i) :=
  (basePatch_isOpenEmbedding i).isOpen_range

theorem markedHyperplaneDomain_source (a : Fin 4) (i : Fin 3) :
    markedHyperplaneDomain i ⊆ (markedCotangentTrivialization a i).baseSet := by
  rw [markedCotangentTrivialization_baseSet]
  exact Subset.rfl

theorem markedHyperplaneDomain_target (i : Fin 3) :
    markedHyperplaneDomain i ⊆ (hyperplaneTrivialization (markedHyperplaneChart i)).baseSet := by
  rw [hyperplaneTrivialization_baseSet]
  exact markedHyperplaneChart_source i

def markedHyperplaneLocalEquiv (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ markedHyperplaneDomain i) : MarkedCotangent a b ≃L[ℂ] HyperplaneFiber b :=
  AnalyticBundleGluing.scaledFiberEquiv (markedCotangentTrivialization a i)
    (hyperplaneTrivialization (markedHyperplaneChart i)) (markedHyperplaneDomain i)
    (markedHyperplaneDomain_source a i) (markedHyperplaneDomain_target i)
    (markedHyperplaneGauge a i) (markedHyperplaneGauge_ne_zero a i) b hb

theorem markedHyperplaneLocalEquiv_coordinate (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ markedHyperplaneDomain i) (α : MarkedCotangent a b) :
    hyperplaneFiberEquiv (markedHyperplaneChart i) b (markedHyperplaneChart_source i b hb)
      (markedHyperplaneLocalEquiv a i b hb α) =
      markedHyperplaneGauge a i b * markedCotangentCoordinateAt a i b hb α := by
  classical
  have h := AnalyticBundleGluing.scaledMap_coordinates (markedCotangentTrivialization a i)
    (hyperplaneTrivialization (markedHyperplaneChart i)) (markedHyperplaneDomain i)
    (markedHyperplaneDomain_source a i) (markedHyperplaneDomain_target i)
    (markedHyperplaneGauge a i) (markedHyperplaneGauge_ne_zero a i) ⟨b,α⟩ hb
  simp only [AnalyticBundleGluing.scaledMap, dite_eq_left hb] at h
  have h1 := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h
  simp only [smul_apply, smul_eq_mul] at h1
  have hs := markedCotangentTrivialization_coordinate a i b hb α
  rw [complexDualModelEquiv_apply] at hs
  change hyperplaneChartCoefficient (markedHyperplaneChart i)
    ⟨b,markedHyperplaneLocalEquiv a i b hb α⟩ =
    markedHyperplaneGauge a i b * ((markedCotangentTrivialization a i) ⟨b,α⟩).2 1 at h1
  have ht := hyperplaneChartCoefficient_eq (markedHyperplaneChart i)
    (⟨b,markedHyperplaneLocalEquiv a i b hb α⟩ : HyperplaneTotal)
    (markedHyperplaneChart_source i b hb)
  exact ht.symm.trans (h1.trans (congrArg (fun c : ℂ => markedHyperplaneGauge a i b * c) hs))

/-- The actual local fiber maps agree on every overlap, including equal-chart overlaps. -/
theorem markedHyperplaneLocalEquiv_compatible (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hi : b ∈ markedHyperplaneDomain i) (hj : b ∈ markedHyperplaneDomain j) :
    markedHyperplaneLocalEquiv a i b hi = markedHyperplaneLocalEquiv a j b hj := by
  apply ContinuousLinearEquiv.ext
  funext α
  apply (hyperplaneFiberEquiv (markedHyperplaneChart j) b (markedHyperplaneChart_source j b hj)).injective
  rw [hyperplane_coordinate_change (markedHyperplaneChart i) (markedHyperplaneChart j) b
    (markedHyperplaneChart_source i b hi) (markedHyperplaneChart_source j b hj),
    markedHyperplaneLocalEquiv_coordinate, markedHyperplaneLocalEquiv_coordinate]
  exact (markedHyperplaneGauge_covector_compatibility a i j b hi hj α).symm

end WP.Geometry.ProjectiveNodal
