import Papers.WP.Proof.Geometry.ActualStockWeakSimilarity.Actual
import Papers.WP.Proof.Spectral.NormalWeakH1.WeakH1
import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLocalH1
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open Set MeasureTheory

/-- Local L2 follows from genuine C0 and actual compact coordinate sets;
no uniform bound or replacement measure is postulated. -/
lemma continuousOn_compact_memLp {K:Set Plane} (hK:IsCompact K)
    (F:Plane→ℂ) (hF:ContinuousOn F K) : MemLp F 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn hF).isBounded.exists_norm_le
  apply MemLp.of_bound (hF.aestronglyMeasurable_of_isCompact hK hK.measurableSet) B
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact hB _ ⟨p,hp,rfl⟩

/-- The original two REAL coordinate directions supply all local H1
requirements for an actual C1 complex function. -/
theorem c1_actual_local_h1 {U:Set Plane} (hU:IsOpen U) (F:Plane→ℂ)
    (hF:ContDiffOn ℝ 1 F U) :
    (∀K:Set Plane,IsCompact K→K⊆U→MemLp F 2 (volume.restrict K)) ∧
    (∀K:Set Plane,IsCompact K→K⊆U→MemLp (fun p=>fderiv ℝ F p (1,0)) 2 (volume.restrict K)) ∧
    (∀K:Set Plane,IsCompact K→K⊆U→MemLp (fun p=>fderiv ℝ F p (0,1)) 2 (volume.restrict K)) ∧
    WeakGradientOn U F (fun p=>fderiv ℝ F p (1,0)) (fun p=>fderiv ℝ F p (0,1)) := by
  refine ⟨?_,?_,?_,weakGradientOn_of_C1 hU F hF⟩
  · intro K hK hKU
    exact continuousOn_compact_memLp hK F (hF.continuousOn.mono hKU)
  · intro K hK hKU
    exact continuousOn_compact_memLp hK _
      (((hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hKU)
  · intro K hK hKU
    exact continuousOn_compact_memLp hK _
      (((hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hKU)
end WP.V5.Spectral.FilledLocalH1
