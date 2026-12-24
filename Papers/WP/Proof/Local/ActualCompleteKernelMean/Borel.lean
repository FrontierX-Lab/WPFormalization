import Papers.WP.Proof.Local.ActualCompleteKernelMean.Exact
import Papers.WP.Proof.Combinatorics.LeadingLimit.Uniform

/-! Genuine measurability of the complete native kernel on positive physical
lengths, derived from the actual same-G finite volume polynomials. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.CompleteMean
open WP.External WP.Critical WP.V5.Local WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.Spectral WP.V5.GenuineChildCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{r n q:ℕ}

lemma measurable_cut_boundaryLengths (D:MulticurveCutData n r)(c:Fin D.components):
 Measurable (fun y:PositiveLengths r=>D.boundaryLengths y.val c):=by
 apply Measurable.of_eval
 intro i
 unfold MulticurveCutData.boundaryLengths
 cases (Fintype.equivFin (D.Boundary c)).symm i with
 | inl a=>exact measurable_const
 | inr e=>exact (measurable_pi_apply e.val.1).comp measurable_subtype_coe

lemma positive_cut_boundaryLengths (D:MulticurveCutData n r)(y:PositiveLengths r)(c:Fin D.components):
 ∀i,0≤D.boundaryLengths y.val c i:=by
 intro i
 unfold MulticurveCutData.boundaryLengths
 cases (Fintype.equivFin (D.Boundary c)).symm i with
 | inl a=>exact le_rfl
 | inr e=>exact (y.property e.val.1).le

lemma measurable_cut_volumeProduct (D:MulticurveCutData n r)(hD:∀c,WP.Stable (D.genus c) (D.boundaryCount c)):
 Measurable (fun y:PositiveLengths r=>D.volumeProduct G y.val):=by
 unfold MulticurveCutData.volumeProduct
 apply Finset.measurable_prod
 intro c _hc
 have hp:Measurable (fun L:Fin (D.boundaryCount c)→ℝ=>WP.boundaryVolumeModel P (D.genus c) (D.boundaryCount c) L):=by
  unfold WP.boundaryVolumeModel
  fun_prop
 have hm:=hp.comp (measurable_cut_boundaryLengths D c)
 convert hm using 1
 funext y
 exact WP.Geometry.wpVolume_eq_boundaryVolumeModel P G (D.genus c) (D.boundaryCount c)
  (D.boundaryLengths y.val c) (hD c) (positive_cut_boundaryLengths D y c)

/-- All complete genus families and all original cusp-label maps remain
inside the measurable finite sum; unstable children contribute exactly0. -/
lemma measurable_jointKernel (S:CutSkeleton r q)(U:Finset (Fin q))(h d:Fin q→ℕ)(g n:ℕ):
 Measurable (fun y:PositiveLengths r=>jointKernel P G S U h d g n y.val):=by
 unfold jointKernel rootCuspKernel
 apply Finset.measurable_sum
 intro gen _hgen
 apply Finset.measurable_sum
 intro sigma _hsigma
 split_ifs with hh
 · exact measurable_cut_volumeProduct (S.cutData gen sigma) hh.1
 · exact measurable_const

end WP.V5.CompleteMean
