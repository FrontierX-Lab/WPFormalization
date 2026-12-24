import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianLaw

/-! The actual disjoint consecutive blocks of a word of marked offspring. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Mark := ℕ × ℕ
private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev BlockEndpoints (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

/-- Split the original word into any finite sequence of consecutive blocks. -/
def actualMarkedWordMultiblockPartition {r : ℕ} (lengths : Fin r → ℕ) :
    (Fin (∑ j, lengths j) → Mark) ≃ᵐ ((j : Fin r) → Fin (lengths j) → Mark) :=
  (MeasurableEquiv.piCongrLeft (fun _ : (Σ j : Fin r, Fin (lengths j)) => Mark)
    (finSigmaFinEquiv (n := lengths)).symm).trans (MeasurableEquiv.piCurry fun _ _ => Mark)

/-- The block partition uses the original consecutive indices. -/
theorem actualMarkedWordMultiblockPartition_apply {r : ℕ} (lengths : Fin r → ℕ)
    (x : Fin (∑ j, lengths j) → Mark) (j : Fin r) (i : Fin (lengths j)) :
    actualMarkedWordMultiblockPartition lengths x j i = x (finSigmaFinEquiv ⟨j, i⟩) := by
  let e := finSigmaFinEquiv (n := lengths)
  let p : Σ j : Fin r, Fin (lengths j) := ⟨j, i⟩
  change MeasurableEquiv.piCongrLeft (fun _ => Mark) e.symm x p = x (e p)
  calc
    _ = MeasurableEquiv.piCongrLeft (fun _ => Mark) e.symm x (e.symm (e p)) := by simp
    _ = _ := MeasurableEquiv.piCongrLeft_apply_apply e.symm
      (β := fun _ : (Σ j : Fin r, Fin (lengths j)) => Mark) x (e p)

/-- The consecutive blocks of the original product word have their exact independent laws. -/
theorem actualMarkedWordMultiblockPartition_measurePreserving {r : ℕ} (lengths : Fin r → ℕ) :
    MeasurePreserving (actualMarkedWordMultiblockPartition lengths)
      (actualMarkedWordProbability (∑ j, lengths j))
      (Measure.pi fun j => actualMarkedWordProbability (lengths j)) := by
  classical
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let e := actualMarkedWordMultiblockPartition lengths
  refine ⟨e.measurable, ?_⟩
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply e.measurable (measurableSet_singleton x)]
  have he : e ⁻¹' {x} = {e.symm x} := by
    ext y
    exact (e.toEquiv.eq_symm_apply).symm
  rw [he, Measure.pi_singleton, Measure.pi_singleton]
  simp_rw [Measure.pi_singleton]
  let g (p : Σ j : Fin r, Fin (lengths j)) := actualBCMarkedOffspring {x p.1 p.2}
  have hEq (p : Σ j : Fin r, Fin (lengths j)) :
      e.symm x (finSigmaFinEquiv p) = x p.1 p.2 := by
    obtain ⟨j, i⟩ := p
    have h := congrFun (congrFun (e.apply_symm_apply x) j) i
    change actualMarkedWordMultiblockPartition lengths (e.symm x) j i = _ at h
    simpa only [actualMarkedWordMultiblockPartition_apply] using h
  calc
    _ = ∏ p : (Σ j : Fin r, Fin (lengths j)), g p := by
      rw [← (finSigmaFinEquiv (n := lengths)).prod_comp
        (fun i => actualBCMarkedOffspring {e.symm x i})]
      exact Finset.prod_congr rfl fun p _ => by rw [hEq]
    _ = _ := Fintype.prod_sigma g

/-- The total walk displacement is the sum of the actual disjoint block displacements. -/
theorem actualMarkedWordSum_multiblock {r : ℕ} (lengths : Fin r → ℕ)
    (x : Fin (∑ j, lengths j) → Mark) :
    actualMarkedWordSum x =
      ∑ j, actualMarkedWordSum (actualMarkedWordMultiblockPartition lengths x j) := by
  unfold actualMarkedWordSum
  simp only [actualMarkedWordMultiblockPartition_apply]
  calc
    _ = ∑ p : (Σ j : Fin r, Fin (lengths j)),
        actualBCMarkedOffspringStep (x (finSigmaFinEquiv p)) :=
      ((finSigmaFinEquiv (n := lengths)).sum_comp _).symm
    _ = _ := Fintype.sum_sigma (fun p => actualBCMarkedOffspringStep (x (finSigmaFinEquiv p)))

/-- The vector of centered, independently scaled endpoints of the actual blocks. -/
def actualMarkedWordMultiblockEndpoints {r : ℕ} (lengths : Fin r → ℕ)
    (x : Fin (∑ j, lengths j) → Mark) : BlockEndpoints r :=
  WithLp.toLp 2 fun j => actualMarkedBridgeEuclideanEndpoint
    (actualMarkedWordMultiblockPartition lengths x j)

/-- The vector of actual block endpoints has the product of their original endpoint laws. -/
theorem actualMarkedWordMultiblockEndpoints_map {r : ℕ} (lengths : Fin r → ℕ) :
    (actualMarkedWordProbability (∑ j, lengths j)).map
        (actualMarkedWordMultiblockEndpoints lengths) =
      (Measure.pi fun j => (actualMarkedBridgeEndpointLaw (lengths j) : Measure Endpoint)).map
        (WithLp.toLp 2) := by
  let e := actualMarkedWordMultiblockPartition lengths
  let F (x : (j : Fin r) → Fin (lengths j) → Mark) (j : Fin r) :=
    actualMarkedBridgeEuclideanEndpoint (x j)
  have hF : Measurable F := measurable_of_countable _
  have hT : Measurable (@WithLp.toLp 2 (∀ _ : Fin r, Endpoint)) :=
    (MeasurableEquiv.toLp 2 _).measurable
  change Measure.map ((WithLp.toLp 2) ∘ F ∘ e)
    (actualMarkedWordProbability (∑ j, lengths j)) = _
  rw [← Measure.map_map hT (hF.comp e.measurable), ← Measure.map_map hF e.measurable,
    (actualMarkedWordMultiblockPartition_measurePreserving lengths).map_eq]
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  rw [show Measure.map F (Measure.pi fun j => actualMarkedWordProbability (lengths j)) =
      Measure.pi (fun j => (actualMarkedBridgeEndpointLaw (lengths j) : Measure Endpoint)) from
    Measure.pi_map_pi (fun _ => (measurable_of_countable _).aemeasurable)]

end WP.V5.Brownian.BC.OrdinaryOffspring
