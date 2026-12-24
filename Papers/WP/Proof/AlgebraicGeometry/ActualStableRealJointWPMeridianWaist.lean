import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianTriple
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceFourCuspPartition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereBased
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereGerms

/-! The true simple waist of a four-cusped reference has a round chart with fixed germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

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

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)

def label (j : Fin 3) : Base :=
  ⟨referenceCentre P j.castSucc, fun h => Fin.castSucc_ne_last j
    (referenceCentre_injective P h)⟩

def ordinary (z : ℍ) : Base := ⟨referenceProjection R z, by
  intro h
  change Sum.inl _ = Sum.inr _ at h
  cases h⟩

theorem label_inj : Injective (label P) := by
  intro i j h
  exact Fin.castSucc_injective 3 (referenceCentre_injective P (congrArg Subtype.val h))

set_option maxHeartbeats 1500000 in
-- Match the two quotient charts through the same classical lift of the deck action.
theorem round_waist (E : Base ≃ₜ ℂ) (a : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (H : ℂ ≃ₜ ℂ) (K : Set ℂ) (ρ : Circle ≃ₜ Circle),
      IsCompact K ∧ EqOn H id Kᶜ ∧
      (∀ t : unitInterval, H (E (ordinary P (a.axis (t.val * a.period)))) =
        (ρ (circleParam t.val) : ℂ)) ∧
      ∀ i, ∀ᶠ z in 𝓝 (E (label P i)), H z = triple (σ i) + (z-E (label P i)) := by
  let : DiscreteTopology (L₀).group := discreteLinear R.val
  let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  let : CompactSpace (FilledPoint (L₀).group) := reference_compact R
  obtain ⟨_,A,hCircle,_,_⟩ :=
    actual_reference_axis_jordan_disk P L₀ (liftHomeomorph R.val L₀) E a ha
  let F : C(unitInterval,ℍ) := ⟨fun t => a.axis (t.val*a.period),
    a.isometry.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
  let γ := (L₀).equivalence.symm a.deck
  have hEnd : F 1 = (γ : SL(2,ℝ)) • F 0 := by
    change a.axis (1*a.period) = (γ : SL(2,ℝ)) • a.axis (0*a.period)
    rw [one_mul,zero_mul,← lift_action R.val L₀ γ, (L₀).equivalence.apply_symm_apply,
      a.translates,zero_add]
  let f := WP.Geometry.HyperbolicModel.SubgroupLoops.projectedLoop Δ₀ F γ hEnd
  have hnorm (t : unitInterval) : A (E (ordinary P (F t))) = (circleParam t.val).val := by
    have ht := hCircle t
    have hproj (z : ℍ) : liftHomeomorph R.val L₀
        (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀ z) = projection R.val z := rfl
    rw [←hproj,Homeomorph.symm_apply_apply] at ht
    exact ht
  have hcount : Nat.card {i : Fin 3 // ‖A (E (label P i))‖ < 1} = 2 := by
    refine original_four_cusp_axis_normalized_partition L₀ P (E.trans A) f hnorm F rfl γ hEnd ?_
    rw [(L₀).equivalence.apply_symm_apply]
    exact WP.V5.Local.CuspLabels.axis_isAxial a
  have havoid (i : Fin 3) : ‖A (E (label P i))‖ ≠ 1 := by
    intro h
    let z : Circle := ⟨_,mem_sphere_zero_iff_norm.mpr h⟩
    obtain ⟨t,ht,he⟩ := circleParam_surjOn (mem_univ z)
    let s : unitInterval := ⟨t,ht⟩
    have hh := E.injective (A.injective ((hnorm s).trans (congrArg Subtype.val he)))
    have hm := congrArg Subtype.val hh
    change Sum.inl _ = Sum.inr _ at hm
    cases hm
  obtain ⟨σ,H,K,ρ,hK,hH,hρ,hm⟩ :=
    normalized A.symm (E ∘ label P) (E.injective.comp (label_inj P)) havoid hcount
  refine ⟨σ,H,K,ρ,hK,hH,fun t => ?_,hm⟩
  have he := hρ (circleParam t.val)
  rw [←hnorm t,A.symm_apply_apply] at he
  exact he

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
