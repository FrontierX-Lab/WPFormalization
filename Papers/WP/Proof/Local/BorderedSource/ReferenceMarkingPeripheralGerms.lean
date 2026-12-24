import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingLift
import Papers.WP.Proof.Local.BorderedSource.ReferencePeripheralHomotopy
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

/-! A quotient marking that fixes neighborhoods of the actual punctures
preserves the original oriented peripheral conjugacy classes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Filter Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.SubgroupLoops (projectedLoop)
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val k)
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

theorem original_SLLift_preserves_one_peripheral_germ
    (h : Old ≃ₜ Old) (F : ℍ ≃ₜ ℍ) (A : MulAut l.group)
    (hF : ∀ z, π₀ (F z) = h (π₀ z)) (hA : ∀ (a : l.group) z, F (a • z) = A a • F z)
    (j : Fin k) (U : Set (FilledPoint l.group)) (hU : IsOpen U)
    (hc : newPoint l.group (peripheralCuspClass R.val l P j) ∈ U)
    (hFix : ∀ y : Old, oldPoint l.group y ∈ U → h y = y) :
    ∃ d : l.group, A (peripheralLift R.val l P j) =
      d * peripheralLift R.val l P j * d⁻¹ := by
  let a := peripheralPrimitive R.val l P j
  let w := UpperHalfPlane.I
  let p : Path w ((a.val : SL(2,ℝ)) • w) := PathConnectedSpace.somePath _ _
  let G₀ : C(unitInterval,ℍ) := p.toContinuousMap
  have hEnd : G₀ 1 = (a.val : SL(2,ℝ)) • G₀ 0 := by
    change p 1 = (a.val : SL(2,ℝ)) • p 0
    rw [p.target,p.source]
  let f := projectedLoop l.group G₀ a.val hEnd
  obtain ⟨g,hfg,hg⟩ := freelyHomotopic_in_original_cusp_neighborhood l.group
    f G₀ rfl a.val hEnd a 1 1 (by simp) U hU hc
  obtain ⟨G,hG,hGEnd⟩ := exists_lift_of_freelyHomotopic l.group f g hfg G₀ rfl a.val hEnd
  have hProj (t : unitInterval) : π₀ (F (G t)) = π₀ (G t) := by
    have hp : π₀ (G t) = g.map t := congrFun hG t
    rw [hF,hp]
    exact hFix _ (hg t)
  obtain ⟨d,hd⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group _ _).mp (hProj 0).symm
  have heq : F ∘ G = (fun t : unitInterval => (d : SL(2,ℝ)) • G t) := by
    have hP : π₀ ∘ F ∘ G = π₀ ∘ (fun t => (d : SL(2,ℝ)) • G t) := by
      funext t
      exact (hProj t).trans (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul l.group d _).symm
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap l.group).eq_of_comp_eq
      (F.continuous.comp G.continuous) ((isometry_smul ℍ (d : SL(2,ℝ))).continuous.comp G.continuous) hP 0 hd.symm
  have hStep (t : unitInterval) : F (G t) = d • G t := congrFun heq t
  have hEnd' : G 1 = a.val • G 0 := hGEnd
  have hConj : A a.val * d = d * a.val := by
    apply IsCancelSMul.right_cancel _ _ (G 0)
    rw [mul_smul,mul_smul,←hStep 0,← hA,←hEnd',hStep 1,hEnd']
  refine ⟨d,?_⟩
  change A a.val = d * a.val * d⁻¹
  rw [←hConj,mul_inv_cancel_right]

/-- A genuine downstairs homeomorphism with fixed germs at all original
punctures yields a real geometric marking automorphism of the same PSL
reference. Its marking lift still projects to the given homeomorphism. -/
theorem original_reference_geometric_marking_of_identity_germs
    (h : Old ≃ₜ Old) (x : ℍ) (hx : ∀ᶠ y in 𝓝 (π₀ x), h y = y)
    (hEnd : ∀ j : Fin k, ∃ U : Set (FilledPoint l.group),
      IsOpen U ∧ newPoint l.group (peripheralCuspClass R.val l P j) ∈ U ∧
        ∀ y : Old, oldPoint l.group y ∈ U → h y = y) :
    ∃ (A : MulAut (Deck R.val)) (F : ℍ ≃ₜ ℍ),
      PreservesPeripheralLabels P A ∧ IsotopicToIdentity F ∧
      (∀ z, π₀ (F z) = h (π₀ z)) ∧
      (∀ (a : Deck R.val) z, F ((a : PSL2) • z) = (A a : PSL2) • F z) := by
  obtain ⟨F,e,_,hNear,hF,hA⟩ := original_SL_quotient_homeomorph_lift_of_local_id l.group h x hx
  let A := l.equivalence.symm.trans (e.trans l.equivalence)
  refine ⟨A,F,?_,WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq F x hNear,hF,?_⟩
  · intro j
    obtain ⟨U,hU,hc,hFix⟩ := hEnd j
    obtain ⟨d,hd⟩ := original_SLLift_preserves_one_peripheral_germ P l h F e hF hA j U hU hc hFix
    refine ⟨l.equivalence d,?_⟩
    change l.equivalence (e ((l.equivalence).symm (P.generator j))) = _
    simpa only [map_mul,map_inv,peripheralLift_project,peripheralLift,MulEquiv.apply_symm_apply] using congrArg l.equivalence hd
  · intro a z
    let a₀ := l.equivalence.symm a
    have hInput : (a : PSL2) • z = (a₀ : SL(2,ℝ)) • z := by
      simpa only [a₀,MulEquiv.apply_symm_apply] using lift_action R.val l a₀ z
    change F ((a : PSL2) • z) = (l.equivalence (e a₀) : PSL2) • F z
    rw [hInput,lift_action R.val l]
    exact hA a₀ z

end WP.V5.Local.BorderedSource
