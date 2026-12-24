import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkSolve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianSmooth

/-! Uniformizing coverings see each supported displacement as a normalized disk motion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



open MeasureTheory WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped ENNReal
local notation "𝔻₀" => ball (0 : ℂ) 1

variable [ChartedSpace ℂ M]
open WP.Geometry.HyperbolicModel
local notation "Γ" r:max => linearGroup (BorderedWP.markedImage r)
local notation "π₁" r:max => oldPoint (Γ r) ∘ OrbitSurface.projection (Γ r)
local notation "SL₂" => SL(2, ℝ)
local notation "p₀" => referenceProjection R

def projected (F : ℍ ≃ₜ ℍ) (S : SL₂) := (E ∘ p₀) ∘ F.symm ∘ diskLift S

def Presents (u : Raw) (F : ℍ ≃ₜ ℍ) : Prop :=
  (∀ (d : Word) z, F ((d : PSL2) • z) = u.val.hom d • F z) ∧
    ∀ S, OrdinaryDisk (projected E F S)

theorem tracked_map {u : Raw} (h : Tracked P E u) : ∃ F : ℍ ≃ₜ ℍ, Presents P E u F := by
  obtain ⟨K,F,hf,he⟩ := h
  refine ⟨F,hf,?_⟩
  intro S z hz
  have ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (π₁ u) :=
    (oldPoint_analytic (Γ u)).comp (OrbitSurface.analytic_projection (Γ u))
  have hh : projected E F S = (K.symm ∘ (π₁ u)) ∘ diskLift S := by
    funext w
    have hw := he (F.symm (diskLift S w))
    rw [F.apply_symm_apply] at hw
    exact ((K.symm_apply_apply _).symm.trans (congrArg K.symm hw))
  constructor
  · rw [hh]
    exact ((K.symm.contMDiff.comp ha) _).comp z (diskLift_analytic S hz)
  obtain ⟨e,he,he'⟩ := (projection_local R) (F.symm (diskLift S z))
  have h' := F.symm.continuous.continuousAt.comp (diskLift_analytic S hz).continuousAt
  have h := h'.eventually (e.open_source.eventually_mem he)
  refine ⟨_,inter_mem (isOpen_ball.mem_nhds hz) h,?_⟩
  intro a ha' b hb hab
  have hw : p₀ (F.symm (diskLift S a)) = p₀ (F.symm (diskLift S b)) := E.injective hab
  rw [he'] at hw
  have hu := F.symm.injective (e.injOn ha'.2 hb.2 hw)
  rw [← diskRead_lift S ha'.1,← diskRead_lift S hb.1,hu]

theorem presented_move (F : ℍ ≃ₜ ℍ) (b : ℍ) (J : M ≃ₜ M)
    {v : Raw} {L : ℍ ≃ₜ ℍ} (hl : Presents P (E.trans J) v L) :
    Lifted J (diskMove b.toSL2R (diskCenter F L b) F L) (projected E F b.toSL2R) := by
  let T := diskCenter F L b
  obtain ⟨u,hu⟩ := diskMove_homeo b.toSL2R T F L
  refine ⟨⟨_,hl.2 T⁻¹,?_⟩,
    diskMove_zero _ _ _ _ b.toSL2R_smul_I (diskCenter_apply _ _ _),u,fun z => (hu z).symm⟩
  intro z _
  change J (E (p₀ (L.symm (diskLift T⁻¹ (diskRead T (L (F.symm (diskLift b.toSL2R z)))))))) =
    J (E (p₀ (F.symm (diskLift b.toSL2R z))))
  rw [diskLift_read,L.symm_apply_apply]

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
