import Papers.WP.Proof.Geometry.FourPointCotangentHyperplane
import Papers.WP.Proof.Geometry.HyperplaneMetricContinuity

set_option maxHeartbeats 800000
noncomputable section
namespace WP.Geometry.MarkedFubiniStudy
open ProjectiveNodal ProjectiveLineBundle FubiniStudy
open Bundle Set Topology
open scoped ComplexConjugate ContDiff Manifold

/-- The concrete Fubini--Study metric transported to the original marked relative cotangent
fiber along the proved analytic identification. This definition does not change its normed-space
or bundle-topology instances. -/
def markedPairing (a : Fin 4) (b : PLine) (α β : MarkedCotangent a b) : ℂ :=
  hyperplanePairing b (markedCotangentHyperplaneFiberEquiv a b α)
    (markedCotangentHyperplaneFiberEquiv a b β)

def markedNormSq (a : Fin 4) (b : PLine) (α : MarkedCotangent a b) : ℝ :=
  hyperplaneNormSq b (markedCotangentHyperplaneFiberEquiv a b α)

def markedTotalNormSq (a : Fin 4) (p : MarkedCotangentTotal a) : ℝ :=
  markedNormSq a p.proj p.snd

lemma markedPairing_conj_symm (a : Fin 4) (b : PLine) (α β : MarkedCotangent a b) :
    conj (markedPairing a b α β) = markedPairing a b β α :=
  hyperplanePairing_conj_symm b _ _

lemma markedPairing_linear_right (a : Fin 4) (b : PLine)
    (α β γ : MarkedCotangent a b) (c d : ℂ) :
    markedPairing a b α (c • β + d • γ) =
      c * markedPairing a b α β + d * markedPairing a b α γ := by
  unfold markedPairing
  rw [(markedCotangentHyperplaneFiberEquiv a b).map_add (c • β) (d • γ),
    (markedCotangentHyperplaneFiberEquiv a b).map_smul c β,
    (markedCotangentHyperplaneFiberEquiv a b).map_smul d γ]
  exact hyperplanePairing_linear_right b _ _ _ c d

lemma markedNormSq_nonneg (a : Fin 4) (b : PLine) (α : MarkedCotangent a b) :
    0 ≤ markedNormSq a b α := hyperplanePairing_self_nonneg b _

lemma markedNormSq_pos (a : Fin 4) (b : PLine) (α : MarkedCotangent a b) (hα : α ≠ 0) :
    0 < markedNormSq a b α := by
  apply hyperplanePairing_self_pos
  exact (map_ne_zero_iff (markedCotangentHyperplaneFiberEquiv a b)
    (markedCotangentHyperplaneFiberEquiv a b).injective).mpr hα

lemma markedPairing_eq_chart (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ markedHyperplaneDomain i) (α β : MarkedCotangent a b) :
    markedPairing a b α β =
      framePairing (lineChart (markedHyperplaneChart i) b)
        (markedHyperplaneGauge a i b * markedCotangentCoordinateAt a i b hb α)
        (markedHyperplaneGauge a i b * markedCotangentCoordinateAt a i b hb β) := by
  rw [markedPairing, hyperplanePairing_eq_chart (markedHyperplaneChart i) b
    (markedHyperplaneChart_source i b hb)]
  rw [markedCotangentHyperplane_coordinate, markedCotangentHyperplane_coordinate]

lemma markedNormSq_eq_chart (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ markedHyperplaneDomain i) (α : MarkedCotangent a b) :
    markedNormSq a b α =
      ‖markedHyperplaneGauge a i b * markedCotangentCoordinateAt a i b hb α‖ ^ 2 /
        (1 + ‖lineChart (markedHyperplaneChart i) b‖ ^ 2) := by
  rw [markedNormSq, hyperplaneNormSq_eq_chart (markedHyperplaneChart i) b
    (markedHyperplaneChart_source i b hb), markedCotangentHyperplane_coordinate]
  rfl

lemma markedNormSq_zero (a : Fin 4) (b : PLine) : markedNormSq a b 0 = 0 := by
  obtain ⟨i,hi⟩ := markedHyperplaneDomain_cover b
  rw [markedNormSq_eq_chart a i b hi]
  simp

lemma markedNormSq_eq_zero_iff (a : Fin 4) (b : PLine) (α : MarkedCotangent a b) :
    markedNormSq a b α = 0 ↔ α = 0 := by
  constructor
  · intro h
    by_contra hα
    exact (markedNormSq_pos a b α hα).ne' h
  · rintro rfl
    exact markedNormSq_zero a b

/-- Continuity is with respect to the original marked Hom-bundle topology. -/
lemma markedTotalNormSq_continuous (a : Fin 4) : Continuous (markedTotalNormSq a) := by
  have he : markedTotalNormSq a =
      hyperplaneTotalNormSq ∘ markedCotangentHyperplaneHomeomorph a := by
    funext p
    rcases p with ⟨b,α⟩
    rw [Function.comp_apply,markedCotangentHyperplaneHomeomorph_fiber]
    rfl
  rw [he]
  exact hyperplaneTotalNormSq_continuous.comp (markedCotangentHyperplaneHomeomorph a).continuous

lemma markedNormSq_duality (a : Fin 4) (b : PLine) (α : MarkedCotangent a b)
    (v : TautologicalFiber b) :
    ‖markedCotangentHyperplaneFiberEquiv a b α v‖ ^ 2 =
      markedNormSq a b α * tautologicalNormSq b v :=
  hyperplaneNormSq_duality b _ v

end WP.Geometry.MarkedFubiniStudy
