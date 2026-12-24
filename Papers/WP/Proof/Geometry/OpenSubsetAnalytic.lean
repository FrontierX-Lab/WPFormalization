import Papers.WP.Proof.Geometry.ProjectiveFourPointLocalModels
import Papers.WP.Proof.Geometry.ProjectiveNodalHolomorphic

noncomputable section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace WP.Geometry.AnalyticOpen

section GeneralModels
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  (I : ModelWithCorners ℂ E H) (J : ModelWithCorners ℂ F K)

theorem contMDiff_intoOpen_model_iff (U : Opens N) (f : M → U) (n : ℕ∞ω) :
    ContMDiff I J n (Subtype.val ∘ f) ↔ ContMDiff I J n f :=
  forall_congr' (fun x => ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f univ x)

end GeneralModels

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N]

/-- The open-submanifold codomain criterion at analytic as well as finite regularity. -/
theorem contMDiffAt_intoOpen_iff (U : Opens N) (f : M → U) (x : M) (n : ℕ∞ω) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) n (Subtype.val ∘ f) x ↔
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) n f x :=
  ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f univ x

theorem contMDiff_intoOpen_iff (U : Opens N) (f : M → U) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) n (Subtype.val ∘ f) ↔
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) n f :=
  forall_congr' (fun x => contMDiffAt_intoOpen_iff U f x n)

end WP.Geometry.AnalyticOpen

namespace WP.Geometry.ProjectiveNodal

def stablePatchOpen : Opens Total :=
  ⟨{p | parameter p ≠ 1}, isOpen_ne.preimage continuous_parameter⟩

def smoothPatchOpen : Opens Total :=
  ⟨{p | parameter p ≠ 0 ∧ parameter p ≠ 1},
    (isOpen_ne.preimage continuous_parameter).inter (isOpen_ne.preimage continuous_parameter)⟩

def stableBaseOpen : Opens ℂ := ⟨{u | u ≠ 1}, isOpen_ne⟩
def smoothBaseOpen : Opens ℂ := ⟨{u | u ≠ 0 ∧ u ≠ 1}, isOpen_ne.inter isOpen_ne⟩

instance stablePatchChartedSpace : ChartedSpace (ℂ × ℂ) StablePatch :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) stablePatchOpen)
instance smoothPatchChartedSpace : ChartedSpace (ℂ × ℂ) SmoothPatch :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) smoothPatchOpen)
instance stableBaseChartedSpace : ChartedSpace ℂ StableBase :=
  inferInstanceAs (ChartedSpace ℂ stableBaseOpen)
instance smoothBaseChartedSpace : ChartedSpace ℂ SmoothBase :=
  inferInstanceAs (ChartedSpace ℂ smoothBaseOpen)

instance stablePatchComplexAnalytic : IsManifold 𝓘(ℂ, ℂ × ℂ) ω StablePatch :=
  inferInstanceAs (IsManifold 𝓘(ℂ, ℂ × ℂ) ω stablePatchOpen)
instance smoothPatchComplexAnalytic : IsManifold 𝓘(ℂ, ℂ × ℂ) ω SmoothPatch :=
  inferInstanceAs (IsManifold 𝓘(ℂ, ℂ × ℂ) ω smoothPatchOpen)
instance stableBaseComplexAnalytic : IsManifold 𝓘(ℂ) ω StableBase :=
  inferInstanceAs (IsManifold 𝓘(ℂ) ω stableBaseOpen)
instance smoothBaseComplexAnalytic : IsManifold 𝓘(ℂ) ω SmoothBase :=
  inferInstanceAs (IsManifold 𝓘(ℂ) ω smoothBaseOpen)

theorem stablePatch_val_analytic :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω (Subtype.val : StablePatch → Total) :=
  contMDiff_subtype_val (U := stablePatchOpen)

theorem smoothPatch_val_analytic :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω (Subtype.val : SmoothPatch → Total) :=
  contMDiff_subtype_val (U := smoothPatchOpen)

theorem smoothBase_val_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : SmoothBase → ℂ) :=
  contMDiff_subtype_val (U := smoothBaseOpen)

theorem stableBase_val_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : StableBase → ℂ) :=
  contMDiff_subtype_val (U := stableBaseOpen)

theorem smoothInclusion_analytic :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω smoothInclusion :=
  (AnalyticOpen.contMDiff_intoOpen_iff stablePatchOpen smoothInclusion ω).mp smoothPatch_val_analytic

theorem smoothProjection_analytic : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω smoothProjection :=
  (AnalyticOpen.contMDiff_intoOpen_iff smoothBaseOpen smoothProjection ω).mp
    (parameter_complex_analytic.comp smoothPatch_val_analytic)

theorem stableProjection_analytic : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω stableProjection :=
  (AnalyticOpen.contMDiff_intoOpen_iff stableBaseOpen stableProjection ω).mp
    (parameter_complex_analytic.comp stablePatch_val_analytic)

end WP.Geometry.ProjectiveNodal
