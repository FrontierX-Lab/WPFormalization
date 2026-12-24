import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalStar
import Batteries.Tactic.OpenPrivate

/-! The sampling space is the uniform original signed tree and its
uniform ordered pair of graph vertices. For arbitrary subsets of this finite
space the probability is their fraction of the total number of samples. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048

open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison
open private spatialVertexFintype pairNonempty from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointMarginals

attribute [local instance] spatialVertexFintype pairNonempty

variable (n : ℕ)

def empirical (s : Set (Input n)) : ℝ :=
  ((PMF.uniformOfFintype (Input n)).toOuterMeasure s).toReal

theorem empirical_eq_card (s : Set (Input n)) :
    empirical n s = (Nat.card s : ℝ) / Nat.card (Input n) := by
  classical
  let F := Finset.univ.filter fun x => x ∈ s
  have he : (F : Set (Input n)) = s := by ext; simp [F]
  rw [empirical, ← he, PMF.toOuterMeasure_apply_finset, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, Nat.card_eq_fintype_card,
    div_eq_mul_inv]

theorem empirical_mono {s t : Set (Input n)} (h : s ⊆ t) : empirical n s ≤ empirical n t := by
  let P := PMF.uniformOfFintype (Input n)
  have htop : P.toOuterMeasure t ≠ ∞ := by
    have hle : P.toOuterMeasure t ≤ P.toOuterMeasure univ :=
      P.toOuterMeasure.mono (subset_univ _)
    rw [(P.toOuterMeasure_apply_eq_one_iff _).mpr (subset_univ _)] at hle
    exact ne_of_lt (hle.trans_lt ENNReal.one_lt_top)
  exact ENNReal.toReal_mono htop (P.toOuterMeasure.mono h)

def observationLaw : ProbabilityMeasure Observation :=
  (planeTripleLaw n).prod (rankTimeLaw (n + 2))

theorem observationLaw_apply (S : Set Observation) :
    (observationLaw n).toMeasure.real S = empirical n (observe n ⁻¹' S) := by
  rw [observationLaw, ← law_fst, ProbabilityMeasure.toMeasure_map, measureReal_def]
  change ((pmf n).toMeasure.map Prod.fst S).toReal = _
  rw [PMF.toMeasure_map _ _ measurable_fst, pmf, PMF.map_comp,
    PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
  rfl

theorem observationLaw_limit {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    Tendsto (fun m => observationLaw (φ m)) atTop (𝓝 (μ.prod unitTimeLaw)) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hμ.prodMk_nhds (rankTimeLaw_limit.comp ((tendsto_add_atTop_nat 2).comp hφ)))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
