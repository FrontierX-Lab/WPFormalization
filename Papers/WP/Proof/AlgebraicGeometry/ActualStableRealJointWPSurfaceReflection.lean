import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceReference
import Papers.WP.Proof.Local.MarkedReference.ActualCommonGermQuotients
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedEndDiskGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorVertical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingMarking

/-! A compact orientable model carries a genuine reflected topological chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Topology WP.Topology.StandardOrientable WP.Geometry.HyperbolicModel.CompleteFiniteType
open Surface.Capping

open WP.Topology.RelativeHomeomorphGerm WP.Topology.PlanarDiskCollarGerm
open WP.Topology.CanonicalOrientableBoundary LeanEval.Topology.ClassificationOfSurfaces
open scoped ComplexConjugate

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

theorem reflected_chart {g : ℕ} (hg : 0 < g)
    (U : X ≃ₜ WP.Topology.StandardOrientable.model g 0) :
    ∃ (p : OpenPartialHomeomorph ℂ X) (J : X ≃ₜ X) (a : ℝ), 0 ∈ p.source ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), J (p z) = p (reflectedAtPhase a z)) := by
  let hv : 1 ≤ g ∨ 1 ≤ 0 := Or.inl hg
  let W := orientableModelHomeomorph g 0 hv
  let R := polygonModelReflection g 0 hv
  let J := U.trans (R.trans U.symm)
  let f (z : ball (0 : ℂ) 1) := U.symm (W.symm (stockInteriorProjection g 0 z))
  have hf : Topology.IsOpenEmbedding f := U.symm.isOpenEmbedding.comp
    (W.symm.isOpenEmbedding.comp (stockInteriorProjection_isOpenEmbedding g 0 hv))
  let _ : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  let c := isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ball (0 : ℂ) 1 → ℂ)
  let p := c.symm.trans (hf.toOpenPartialHomeomorph f)
  have hp (z : ball (0 : ℂ) 1) : p z.val = f z := by
    have he : c.symm z.val = z := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
    change (hf.toOpenPartialHomeomorph f) (c.symm z.val) = _
    rw [he, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  let a := seamTurn g 0
  refine ⟨p, J, a, ?_, ?_⟩
  · refine ⟨?_, mem_univ _⟩
    change 0 ∈ c.target
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨0, mem_ball_self zero_lt_one⟩, rfl⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : 0 < (1 : ℝ)))]
    with z hz
  have hzr : reflectedAtPhase a z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, reflectedAtPhase_norm]
    exact mem_ball_zero_iff.mp hz
  let z₀ : ball (0 : ℂ) 1 := ⟨z, hz⟩
  let z₁ : ball (0 : ℂ) 1 := ⟨reflectedAtPhase a z, hzr⟩
  change J (p z₀.val) = p z₁.val
  rw [hp, hp]
  change U.symm (R (U (U.symm _))) = U.symm _
  rw [U.apply_symm_apply]
  apply congrArg U.symm
  change R (W.symm (Quot.mk (OrientableRel g 0) ⟨z, ball_subset_closedBall hz⟩)) = _
  rw [polygonModelReflection_representative]
  apply congrArg (W.symm ∘ Quot.mk (OrientableRel g 0))
  apply Subtype.ext
  exact polygonReflection_matches_phase z

variable [ChartedSpace ℂ X] [ChartedSpace ℂ M]

def centered (x : X) : OpenPartialHomeomorph X ℂ :=
  (chartAt ℂ x).trans (Homeomorph.subRight (chartAt ℂ x x)).toOpenPartialHomeomorph

theorem center_source (x : X) : x ∈ (centered x).source := ⟨mem_chart_source _ x, mem_univ _⟩

@[simp] theorem center_zero (x : X) : centered x x = 0 := sub_self _

theorem center_target (x : X) : 0 ∈ (centered x).target := by
  simpa only [center_zero] using (centered x).map_source (center_source x)

@[simp] theorem center_inverse (x : X) : (centered x).symm 0 = x := by
  simpa only [center_zero] using (centered x).left_inv (center_source x)

variable [IsManifold 𝓘(ℂ) ∞ X] [IsManifold 𝓘(ℂ) ∞ M]

theorem center_smooth (x : X) {z : X} (hz : z ∈ (centered x).source) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (centered x) z := by
  have ha := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
    (chart_mem_maximalAtlas x) hz.1
  exact (show ContDiffAt ℂ ∞ (fun w : ℂ => w - chartAt ℂ x x) (chartAt ℂ x z) from
    contDiffAt_id.sub contDiffAt_const).contMDiffAt.comp z ha

theorem center_inverse_smooth (x : X) {z : ℂ} (hz : z ∈ (centered x).target) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (centered x).symm z := by
  have ha := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
    (chart_mem_maximalAtlas x) hz.2
  exact ha.comp z (show ContDiffAt ℂ ∞ (fun w : ℂ => w + chartAt ℂ x x) z from
    contDiffAt_id.add contDiffAt_const).contMDiffAt


end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
