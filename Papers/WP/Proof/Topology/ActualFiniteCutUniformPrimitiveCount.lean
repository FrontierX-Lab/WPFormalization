import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalDoubling
import Papers.WP.Proof.Critical.PrimitiveCount

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut.CWCount

open PrimitiveAxisBridge ConvexDomain OriginalBD WP.External.HyperbolicPacking
open WP.Critical.PrimitivePacking

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "D" => doublingClassics Δ F z hz hf hs hd

/-- The actual usual genus/cusp/physical-boundary complexity, in the original normalization. -/
def geometricComplexity : ℝ :=
  2 * ((B).genus : ℝ) - 2 + (B).cusps + (B).boundaries

theorem geometricComplexity_eq_negativeEuler :
    geometricComplexity Δ F z hz hf hs hd = ((B).negativeEuler : ℝ) := by
  have he : ((B).negativeEuler : ℝ) + 2 =
      2 * ((B).genus : ℝ) + (B).cusps + (B).boundaries := by
    exact_mod_cast (B).euler_eq
  unfold geometricComplexity
  linarith

/-- Strict positivity is proved internally, never a new finite-cut input. -/
theorem original_negativeEuler_pos : 0 < (B).negativeEuler := by
  have h := geometric_stability Δ F z hz hf hs hd
  change 0 < 2 * geometricGenus Δ F z hz hf hs hd +
    Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass (pieceGroup Δ F z)) +
    Nat.card (ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z))) - 2
  omega

theorem geometricComplexity_pos : 0 < geometricComplexity Δ F z hz hf hs hd := by
  rw [geometricComplexity_eq_negativeEuler]
  exact_mod_cast original_negativeEuler_pos Δ F z hz hf hs hd

/-- The full original finite-cut spectrum has the actual doubled-area count bound. -/
theorem actual_short_card_bound (L : ℝ) :
    (finiteCutShortClasses Δ hf F hs hd z hz L).card ≤
      primitiveCountBound (4 * Real.pi * geometricComplexity Δ F z hz hf hs hd) L := by
  have hK : ((B).negativeEuler : ℝ) ≤ geometricComplexity Δ F z hz hf hs hd :=
    (geometricComplexity_eq_negativeEuler Δ F z hz hf hs hd).ge
  exact (short_card_le_double B D L).trans
    (complete_short_card_bound (D).curves (D).packing _ L (double_area_bound B D _ hK))

/-- The SAME actual B and full Geometry9 catalog appear, not a substituted finite list. -/
theorem actual_short_catalog (L : ℝ) :
    (B).curves.short L = finiteCutShortClasses Δ hf F hs hd z hz L := rfl

/-- The constant is chosen before every actual group, metric, finite cut and component. -/
theorem uniform_finiteCut_primitive_count (K L : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
        (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
        (hs : ∀ c ∈ F, Set.InjOn
          (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
          (Ico 0 (Classes.length Δ c)))
        (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
        (z : ℍ) (hz : z ∈ cutOpen Δ F),
        geometricComplexity Δ F z hz hf hs hd ≤ K →
          ((finiteCutShortClasses Δ hf F hs hd z hz L).card : ℝ) ≤ C := by
  obtain ⟨C, hC, hcount⟩ := bounded_primitive_count K L
  refine ⟨C, hC, ?_⟩
  intro Δ _ _ hf F hs hd z hz hK
  apply hcount (borderedGeometry Δ F z hz hf hs hd) (doublingClassics Δ F z hz hf hs hd)
  · exact_mod_cast original_negativeEuler_pos Δ F z hz hf hs hd
  · rwa [← geometricComplexity_eq_negativeEuler]

end WP.Geometry.HyperbolicModel.FiniteCut.CWCount
