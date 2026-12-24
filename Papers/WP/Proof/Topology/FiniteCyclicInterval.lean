import Papers.WP.Proof.Topology.FiniteCyclicIntervalInjective
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Finite cyclic interval gluing

The quotient of `m > 0` unit intervals with successive endpoints identified is
parameterized by the standard circle. All endpoint identifications, including
closure of the final edge and the one-edge case, are proved explicitly.
-/

noncomputable section
open Set

namespace WP.Topology.FiniteCyclicInterval
open WP.External.FiniteCyclicIntervalGeometry

/-- Affine parametrization of each segment in the standard additive circle. -/
def segmentMap (m : ℕ) (p : Fin m × unitInterval) : AddCircle (1 : ℝ) :=
  (((p.1.val : ℝ) + (p.2 : ℝ)) / (m : ℝ) : ℝ)

lemma segmentMap_endpoint (m : ℕ) (hm : 0 < m) (j : Fin m) :
    segmentMap m (j, 1) = segmentMap m (next m hm j, 0) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  by_cases hj : j.val + 1 < m
  · simp [segmentMap, next, Nat.mod_eq_of_lt hj, Nat.cast_add, Nat.cast_one]
  · have he : j.val + 1 = m := by omega
    have he' : (j.val : ℝ) + 1 = m := by exact_mod_cast he
    simp [segmentMap, next, he, he', hm', AddCircle.coe_period]

/-- The endpoint relation is respected by the affine parametrization. -/
lemma segmentMap_respects (m : ℕ) (hm : 0 < m)
    (p q : Fin m × unitInterval) (h : endpointRelation m hm p q) :
    segmentMap m p = segmentMap m q := by
  rcases p with ⟨j, s⟩
  rcases h with ⟨hs, rfl⟩
  change s = 1 at hs
  subst s
  exact segmentMap_endpoint m hm j

/-- The map from the actual polygon quotient to the additive circle. -/
def polygonMap (m : ℕ) (hm : 0 < m) : Polygon m hm → AddCircle (1 : ℝ) :=
  Quot.lift (segmentMap m) (segmentMap_respects m hm)

@[simp] lemma polygonMap_mk (m : ℕ) (hm : 0 < m) (p : Fin m × unitInterval) :
    polygonMap m hm (Quot.mk _ p) = segmentMap m p := rfl

lemma continuous_segmentMap (m : ℕ) : Continuous (segmentMap m) := by
  apply (AddCircle.continuous_mk' (1 : ℝ)).comp
  have hc : Continuous (fun j : Fin m => (j.val : ℝ)) := continuous_of_discreteTopology
  exact (hc.comp continuous_fst |>.add (continuous_subtype_val.comp continuous_snd)).div_const _

lemma continuous_polygonMap (m : ℕ) (hm : 0 < m) : Continuous (polygonMap m hm) :=
  continuous_quot_lift _ (continuous_segmentMap m)

lemma segmentMap_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (segmentMap m) := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  intro z
  obtain ⟨x, hx, rfl⟩ := by
    simpa only [mem_image] using
      (AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ z)
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x < 1 := by simpa using hx.2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmx : 0 ≤ (m : ℝ) * x := mul_nonneg hm'.le hx0
  have hj : ⌊(m : ℝ) * x⌋₊ < m :=
    (Nat.floor_lt hmx).mpr (by nlinarith)
  let j : Fin m := ⟨⌊(m : ℝ) * x⌋₊, hj⟩
  let s : unitInterval := ⟨(m : ℝ) * x - ⌊(m : ℝ) * x⌋₊,
    ⟨sub_nonneg.mpr (Nat.floor_le hmx), (Nat.self_sub_floor_lt_one _).le⟩⟩
  refine ⟨(j, s), ?_⟩
  unfold segmentMap
  congr 1
  dsimp [j, s]
  field_simp
  ring

lemma polygonMap_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (polygonMap m hm) := by
  intro z
  obtain ⟨p, hp⟩ := segmentMap_surjective m hm z
  exact ⟨Quot.mk _ p, hp⟩

lemma polygonMap_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (polygonMap m hm) := by
  intro p q h
  induction p using Quot.ind with
  | _ p =>
    induction q using Quot.ind with
    | _ q => exact quot_eq_of_circle_coordinate_eq hm p q h

/-- The continuous bijection from the compact finite polygon to the Hausdorff
circle is a homeomorphism. -/
def polygonHomeomorph (m : ℕ) (hm : 0 < m) : Polygon m hm ≃ₜ AddCircle (1 : ℝ) :=
  (Equiv.ofBijective (polygonMap m hm)
    ⟨polygonMap_injective m hm, polygonMap_surjective m hm⟩).toHomeomorphOfContinuousClosed
      (continuous_polygonMap m hm) (continuous_polygonMap m hm).isClosedMap

/-- The actual circle-to-polygon homeomorphism, with no external hypotheses. -/
def circleHomeomorph (m : ℕ) (hm : 0 < m) : AddCircle (1 : ℝ) ≃ₜ Polygon m hm :=
  (polygonHomeomorph m hm).symm

@[simp] theorem circleHomeomorph_segment (m : ℕ) (hm : 0 < m)
    (j : Fin m) (s : unitInterval) :
    circleHomeomorph m hm ((((j.val : ℝ) + (s : ℝ)) / (m : ℝ)) : ℝ) =
      Quot.mk _ (j, s) :=
  (polygonHomeomorph m hm).symm_apply_apply (Quot.mk _ (j, s))

/-- Implementation of the original cyclic interval gluing interface. This
closes the exact interface for every positive number of segments. -/
theorem classics : Classics where
  circle m hm := ⟨circleHomeomorph m hm, circleHomeomorph_segment m hm⟩

end WP.Topology.FiniteCyclicInterval
