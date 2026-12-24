import Papers.WP.Proof.Geometry.ActualCompleteIdentityDoubling
import Papers.WP.Proof.Critical.PrimitiveCount

/-! The original bordered primitive-count theorem on the actual complete geometric genus/cusp B. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.External.HyperbolicPacking WP.Critical.PrimitivePacking

namespace WP.Geometry.HyperbolicModel.CompleteFiniteType

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- The usual geometric 2g−2+n, formed in ℝ from the actual core-pair genus and cusp cardinal. -/
def geometricComplexity : ℝ := 2 * (geometricGenus Γ hf : ℝ) - 2 + (cuspNumber Γ : ℝ)

theorem geometricComplexity_eq_negativeEuler :
    geometricComplexity Γ hf = (negativeEuler Γ hf : ℝ) := by
  have h : (negativeEuler Γ hf : ℝ) + 2 =
      2 * (geometricGenus Γ hf : ℝ) + (cuspNumber Γ : ℝ) := by
    exact_mod_cast negativeEuler_eq Γ hf
  unfold geometricComplexity
  linarith

theorem geometricComplexity_pos : 0 < geometricComplexity Γ hf := by
  rw [geometricComplexity_eq_negativeEuler]
  exact_mod_cast negativeEuler_pos Γ hf

/-- The original complete surface has the actual 2π(2g−2+n) area, not an assumed label. -/
theorem actual_area_genus_cusps : OrbitSurface.area Γ univ =
    ENNReal.ofReal (2 * Real.pi * (2 * (geometricGenus Γ hf : ℝ) - 2 + (cuspNumber Γ : ℝ))) := by
  change OrbitSurface.area Γ univ = ENNReal.ofReal (2 * Real.pi * geometricComplexity Γ hf)
  rw [geometricComplexity_eq_negativeEuler]
  exact geometric_gauss_bonnet Γ hf

/-- Consume the original bordered-to-complete count pipeline with the actual identity D.
Its exact unchanged area improves the general doubled 4π normalization to 2π. -/
theorem geometric_short_card_bound (L : ℝ) :
    (ActualSurface.shortClassesOfFiniteArea Γ hf L).card ≤
      primitiveCountBound
        (2 * Real.pi * (2 * (geometricGenus Γ hf : ℝ) - 2 + (cuspNumber Γ : ℝ))) L := by
  let B := completeBorderedGeometry Γ hf
  let D := identityDoubling Γ hf
  have hnonneg : 0 ≤ 2 * Real.pi * geometricComplexity Γ hf :=
    le_of_lt (mul_pos (by positivity) (geometricComplexity_pos Γ hf))
  have hA : (D.complete.area univ).toReal ≤ 2 * Real.pi * geometricComplexity Γ hf := by
    change (OrbitSurface.area Γ univ).toReal ≤ 2 * Real.pi * geometricComplexity Γ hf
    rw [actual_area_genus_cusps Γ hf]
    change (ENNReal.ofReal (2 * Real.pi * geometricComplexity Γ hf)).toReal ≤
      2 * Real.pi * geometricComplexity Γ hf
    exact le_of_eq (ENNReal.toReal_ofReal hnonneg)
  exact (short_card_le_double B D L).trans
    (complete_short_card_bound D.curves D.packing _ L hA)

/-- This ACTUALLY instantiates the original bordered conditional theorem. The positive
constant is chosen before the group and metric, using the real geometric complexity. -/
theorem uniform_geometric_primitive_count (K L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (hf : OrbitSurface.area Γ univ ≠ ⊤), geometricComplexity Γ hf ≤ K →
        ((ActualSurface.shortClassesOfFiniteArea Γ hf L).card : ℝ) ≤ C := by
  obtain ⟨C, hC, hcount⟩ := bounded_primitive_count K L
  refine ⟨C, hC, ?_⟩
  intro Γ _ _ hf hK
  apply hcount (completeBorderedGeometry Γ hf) (identityDoubling Γ hf)
  · change 0 < (negativeEuler Γ hf : ℝ)
    exact_mod_cast negativeEuler_pos Γ hf
  · change (negativeEuler Γ hf : ℝ) ≤ K
    rwa [← geometricComplexity_eq_negativeEuler]

/-- A positive bound for each fixed genuine genus/cusp type, uniform over its actual metrics. -/
theorem uniform_genus_cusp_primitive_count (g n : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (hf : OrbitSurface.area Γ univ ≠ ⊤), geometricGenus Γ hf = g → cuspNumber Γ = n →
        ((ActualSurface.shortClassesOfFiniteArea Γ hf L).card : ℝ) ≤ C := by
  obtain ⟨C, hC, hcount⟩ :=
    uniform_geometric_primitive_count (2 * (g : ℝ) - 2 + (n : ℝ)) L
  refine ⟨C, hC, ?_⟩
  intro Γ _ _ hf hg hn
  apply hcount Γ hf
  simp only [geometricComplexity, hg, hn, le_refl]

end WP.Geometry.HyperbolicModel.CompleteFiniteType
