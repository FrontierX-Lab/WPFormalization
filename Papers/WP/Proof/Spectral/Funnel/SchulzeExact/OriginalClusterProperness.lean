import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalClusterFixedIndex

/-! The original cluster kernel is proper with uniformly bounded window counts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.Probability WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.ActualOrientedPrimitive WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof

open WP.External.PantsCluster Filter

def clusterFibre (s L : ℝ≥0) :=
  {i : OriginalClusterIndex // originalClusterLength i s ∈ Iic L}

theorem prefix_embedding (L : ℝ≥0) :
    ∃ S : Finset PositivePantsClass, ∀ s : ℝ≥0, Nonempty (clusterFibre s L ↪ S) := by
  obtain ⟨S, hS⟩ := original_two_cusp_global_catalogue L
  refine ⟨S, fun s => ⟨⟨fun i => ⟨positiveClassOne (i.val, true),
    hS s _ (Real.toNNReal_le_iff_le_coe.mp i.property)⟩, ?_⟩⟩⟩
  intro i j h
  exact Subtype.ext (congrArg Prod.fst (positiveClassOne.injective (congrArg Subtype.val h)))

theorem kernel_natCard (s L : ℝ≥0) :
    PoissonCluster.indexedKernelMeasure originalClusterLength s (Iic L) =
      (Nat.card (clusterFibre s L) : ℝ≥0∞) := by
  obtain ⟨S, hS⟩ := prefix_embedding L
  obtain ⟨e⟩ := hS s
  let : Finite {i : OriginalClusterIndex // originalClusterLength i s ∈ Iic L} :=
    Finite.of_injective e e.injective
  exact WP.RandomGeometry.sum_dirac_apply_eq_natCard
    (fun i => originalClusterLength i s) _ measurableSet_Iic

theorem cluster_kernel_uniform_bound (L : ℝ≥0) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ s : ℝ≥0, 0 < s →
      PoissonCluster.indexedKernelMeasure originalClusterLength s (Iic L) ≤ C := by
  obtain ⟨S, hS⟩ := prefix_embedding L
  refine ⟨(Nat.card S : ℝ≥0∞), ENNReal.natCast_lt_top _, fun s _ => ?_⟩
  obtain ⟨e⟩ := hS s
  rw [kernel_natCard]
  exact_mod_cast Nat.card_le_card_of_injective e e.injective

theorem cluster_kernel_proper (L s : ℝ≥0) (h : 2 * L < s) :
    PoissonCluster.indexedKernelMeasure originalClusterLength s (Iic L) = 0 := by
  rw [original_cluster_kernel_measure s (lt_of_le_of_lt (by positivity) h)]
  exact original_two_cusp_prefix_cutoff _ _ (by exact_mod_cast h)

lemma length_measurable (i : OriginalClusterIndex) : Measurable (originalClusterLength i) :=
  (original_cluster_length_continuous i).measurable

end WP.V5.Spectral.SchulzeExact
