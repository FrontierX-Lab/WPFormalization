import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.OffspringExponentialMoment
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The original size-biased black-parent law has an exponential moment
in the actual binary distance to its literal marked continuing child. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot CutRootComparison WP.V5.Brownian.BC.Geometry

/-- True number of binary edges in the marked continuing black step. -/
def actualBlackMutantPhysicalEdgeLength (d : BlackMutantRootSeed) : ℕ :=
  match d.2.2.val.val with
  | .inl _ => 0
  | .inr j => (nodeAddress d.1.shape (embedLeafNode d.1.shape j)).length

theorem measurable_actualBlackMutantPhysicalEdgeLength :
    Measurable actualBlackMutantPhysicalEdgeLength := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  let f (j : BlackOffspringPort p) := match j.val.val with
    | .inl _ => 0
    | .inr j => (nodeAddress p.shape (embedLeafNode p.shape j)).length
  have he : actualBlackMutantPhysicalEdgeLength ∘ Sigma.mk p =
      (fun z : Coordinates p.shape × BlackOffspringPort p => f z.2) := by
    funext z
    cases h : z.2.val.val <;> simp [actualBlackMutantPhysicalEdgeLength, f, h]
  rw [he]
  exact (measurable_of_countable f).comp measurable_snd

private theorem nodeAddress_length_le_numNodes (s : Shape) (v : NodeIndex s) :
    (nodeAddress s v).length ≤ s.numNodes := by
  induction s with
  | nil => cases v; exact le_rfl
  | node u L R ihL ihR =>
    cases u
    rcases v with _ | (v | v)
    · exact Nat.zero_le _
    · change (nodeAddress L v).length + 1 ≤ L.numNodes + R.numNodes + 1
      have h := ihL v
      omega
    · change (nodeAddress R v).length + 1 ≤ L.numNodes + R.numNodes + 1
      have h := ihR v
      omega

/-- A true marked port path is bounded by the genuine ordinary arity,
without dropping the original red mark from the underlying patch. -/
theorem actualBlackMutantPhysicalEdgeLength_le_arity (d : BlackMutantRootSeed) :
    actualBlackMutantPhysicalEdgeLength d ≤ blackPorts d.1 - 1 := by
  have hN := (cutRoot_size_dictionary d.1 (blackPorts d.1) rfl).2.2
  have hRed := redBit_le_one d.1
  have hSize : d.1.shape.numNodes ≤ blackPorts d.1 - 1 := by omega
  unfold actualBlackMutantPhysicalEdgeLength
  cases h : d.2.2.val.val with
  | inl u => exact Nat.zero_le _
  | inr j =>
    exact (nodeAddress_length_le_numNodes d.1.shape (embedLeafNode d.1.shape j)).trans hSize

private theorem sizeBiased_exp_half_le (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ENNReal.ofReal (Real.exp ((δ / 2) * (k : ℝ))) * (k : ℝ≥0∞) ≤
      ENNReal.ofReal (2 / δ) * ENNReal.ofReal (Real.exp (δ * (k : ℝ))) := by
  rw [← ENNReal.ofReal_natCast k,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / δ)]
  apply ENNReal.ofReal_le_ofReal
  let c := (δ / 2) * (k : ℝ)
  have h : c ≤ Real.exp c := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp c)
  have hScale : (k : ℝ) = (2 / δ) * c := by dsimp [c]; field_simp
  have hExp : Real.exp (δ * (k : ℝ)) = Real.exp c * Real.exp c := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  change Real.exp c * (k : ℝ) ≤ 2 / δ * Real.exp (δ * (k : ℝ))
  rw [hExp,hScale]
  calc
    _ = (2 / δ) * Real.exp c * c := by ring
    _ ≤ (2 / δ) * Real.exp c * Real.exp c := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := mul_assoc ..

/-- Exponential integrability holds under the actual original marked
black-root law used by the independent native Kesten spine. -/
theorem actualBlackMutantPhysicalEdgeLength_exponential_moment :
    ∃ δ : ℝ, 0 < δ ∧
      (∫⁻ d : BlackMutantRootSeed,
        ENNReal.ofReal (Real.exp (δ * (actualBlackMutantPhysicalEdgeLength d : ℝ)))
          ∂blackMutantRootMeasure) ≠ ∞ := by
  obtain ⟨δ,hδ,hWeights⟩ := original_offspring_exponential_moment
  let K (d : BlackMutantRootSeed) := blackPorts d.1 - 1
  let F (k : ℕ) := ENNReal.ofReal (Real.exp ((δ / 2) * (k : ℝ)))
  have hK : Measurable K := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    change Measurable (fun _ : Coordinates p.shape × BlackOffspringPort p => blackPorts p - 1)
    exact measurable_const
  have hFinite : (∫⁻ d, F (K d) ∂blackMutantRootMeasure) ≠ ∞ := by
    rw [← lintegral_map (measurable_of_countable F) hK,lintegral_countable']
    simp only [K,blackMutantRootMeasure_offspring_atom,← mul_assoc]
    have hLe : (∑' k : ℕ, (F k * (k : ℝ≥0∞)) * rawOffspringWeight k) ≤
        ENNReal.ofReal (2 / δ) *
          (∑' k : ℕ, ENNReal.ofReal (Real.exp (δ * (k : ℝ))) * rawOffspringWeight k) := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sizeBiased_exp_half_le δ hδ k) bot_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWeights) hLe
  refine ⟨δ / 2,half_pos hδ,ne_top_of_le_ne_top hFinite (lintegral_mono fun d => ?_)⟩
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast actualBlackMutantPhysicalEdgeLength_le_arity d) (half_pos hδ).le))

end WP.V5.Brownian.BC.OrdinaryOffspring
