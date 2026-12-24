import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableDeep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingType
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledCompact

/-! A fixed reference deck group controls parabolics in all the complete marked planes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Filter

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
local notation "SL₂" => SL(2, ℝ)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.BorderedSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.BasedCarrier
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods.Filling

variable {n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
local notation "D₀" => Deck R.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "G" r:max => BorderedWP.markedImage r
local notation "Δ" r:max => linearGroup (G r)
local notation "T" r:max => classicalLift (Deck (G r)) (And.right (Subtype.property (G r)))

def lift (ρ : Raw) : D₀ ≃* (Δ ρ) :=
  (markedImageDeckEquiv (completeMarking ρ)).trans (T ρ).equivalence.symm

theorem lift_eval (ρ : Raw) (a : D₀) :
    ((T ρ).equivalence (lift ρ a) : PSL2) = ρ.val.hom a :=
  congrArg (fun b : Deck (G ρ) => (b : PSL2))
    ((T ρ).equivalence.apply_symm_apply (markedImageDeckEquiv (completeMarking ρ) a))

theorem lift_smul (ρ : Raw) (a : D₀) (x : ℍ) :
    (lift ρ a : SL₂) • x = ρ.val.hom a • x := by
  rw [← lift_action _ (T ρ) (lift ρ a) x,lift_eval]

theorem lift_continuous (a : D₀) :
    Continuous (fun p : Raw × ℍ => (lift p.1 a : SL₂) • p.2) := by
  simp_rw [lift_smul]
  exact ((continuous_representation_evaluation R a).comp
    (continuous_subtype_val.comp continuous_fst)).smul continuous_snd

theorem lift_cusp (ρ τ : Raw) (a : D₀)
    (h : lift ρ a ∈ primitiveParabolics (Δ ρ)) :
    lift τ a ∈ primitiveParabolics (Δ τ) := by
  have ha := (Developing.parabolic_lift_iff (G ρ) (T ρ) (lift ρ a)).mpr ⟨h.1,h.2.1⟩
  rw [lift_eval] at ha
  have hb : IsParabolicPSL ((T τ).equivalence (lift τ a) : PSL2) := by
    rw [lift_eval]
    exact (τ.property.cusps a).mpr ((ρ.property.cusps a).mp ha)
  obtain ⟨hb',hc⟩ := (Developing.parabolic_lift_iff (G τ) (T τ) (lift τ a)).mp hb
  refine ⟨hb',hc,fun b k hk he => ?_⟩
  obtain ⟨c,rfl⟩ := (lift τ).surjective b
  rw [← map_pow] at he
  apply h.2.2 (lift ρ c) k hk
  rw [← map_pow,(lift τ).injective he]

theorem centre_radius (ρ : Raw) (o : ℍ) :
    ∃ d > 0, ∀ b : Δ ρ, b ≠ 1 → d ≤ dist o ((b : SL₂) • o) := by
  obtain ⟨U,ho,hU,hi⟩ :=
    (OrbitSurface.projection_isCoveringMap (Δ ρ)).isLocalHomeomorph.isLocallyInjective o
  obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp ho o hU
  refine ⟨d,hd,fun b hb => le_of_not_gt fun hg => ?_⟩
  have hx : b • o ∈ U := hs (mem_ball.mpr ((dist_comm _ _).trans_lt hg))
  have he := hi hx hU (OrbitSurface.projection_smul (Δ ρ) b o)
  exact hb (IsCancelSMul.right_cancel b 1 o (he.trans (one_smul _ _).symm))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
