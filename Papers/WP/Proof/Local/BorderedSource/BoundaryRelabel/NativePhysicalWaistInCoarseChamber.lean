import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeChamberTranslate
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCofiniteMixedCutCore
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberAmbientWaistLift
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementReferencePants

/-! Place the two actual physical waist lifts at the same literal native
coarse chamber, carrying the original relative deck translation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- The physically based original PSL representative of the specified
native primitive, with its original axis period. -/
def nativeShiftedPhysicalWaist (c : Classes.Primitive l.group) (g : l.group) : PSLAxis R.val :=
  WP.V5.Local.CoreSL.axisToPSL R.val l (nativeTranslatedPrimitiveAxis l.group g (Classes.representative l.group c))

omit [DiscreteTopology l.group] in
/-- Its actual whole lifted line is the original native lift. -/
theorem nativeShiftedPhysicalWaist_range (c : Classes.Primitive l.group) (g : l.group) :
    range (nativeShiftedPhysicalWaist R l c g).axis = axisLift l.group c g := by
  change range (fun t => g • (Classes.representative l.group c).axis t) = _
  exact range_comp _ _

omit [DiscreteTopology l.group] in
/-- The literal native translated primitive has the same full downstairs
projection and keeps the actual one-period injectivity. -/
theorem nativeShiftedPhysicalWaist_trace_simple
    (c : Classes.Primitive l.group) (g : l.group)
    (hs : InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c))) :
    liftHomeomorph R.val l '' Classes.trace l.group c = curveTrace (nativeShiftedPhysicalWaist R l c g) ∧
    InjOn (projection R.val ∘ (nativeShiftedPhysicalWaist R l c g).axis)
      (Ico 0 (nativeShiftedPhysicalWaist R l c g).period) := by
  constructor
  · rw [←projection_axisLift l.group c g,image_image]
    change projection R.val '' axisLift l.group c g = projection R.val '' range (nativeShiftedPhysicalWaist R l c g).axis
    rw [nativeShiftedPhysicalWaist_range]
  · intro x hx y hy he
    have hp : OrbitSurface.projection l.group (g • (Classes.representative l.group c).axis x) =
        OrbitSurface.projection l.group (g • (Classes.representative l.group c).axis y) :=
      (liftHomeomorph R.val l).injective he
    rw [OrbitSurface.projection_smul,OrbitSurface.projection_smul] at hp
    exact hs hx hy hp

/-- If the two true waists meet at the indicated original relative lift,
a single choice of coarse chamber translates both into its actual interior. -/
theorem original_native_both_waists_lift_inside_coarse_chamber
    {m : ℕ} (K : Fin m → PSLAxis R.val) (v : Vertex R.val K)
    (c d : Classes.Primitive l.group) (γ : l.group)
    (hTraceC : liftHomeomorph R.val l '' Classes.trace l.group c ⊆ projection R.val '' componentRegion R.val K v)
    (hTraceD : liftHomeomorph R.val l '' Classes.trace l.group d ⊆ projection R.val '' componentRegion R.val K v)
    (hSC : InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hSD : InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group d).axis)
      (Ico 0 (Classes.length l.group d)))
    (hMeet : (axisLift l.group c 1 ∩ axisLift l.group d γ).Nonempty) :
    ∃ δ : l.group,
      range (nativeShiftedPhysicalWaist R l c δ).axis ⊆ componentRegion R.val K v ∧
      range (nativeShiftedPhysicalWaist R l d (δ*γ)).axis ⊆ componentRegion R.val K v := by
  obtain ⟨q,hQ,hQ'⟩ := hMeet
  have hRef : liftHomeomorph R.val l (OrbitSurface.projection l.group q) ∈ projection R.val '' componentRegion R.val K v :=
    hTraceC ⟨_,(projection_axisLift l.group c 1) ▸ mem_image_of_mem _ hQ,rfl⟩
  obtain ⟨p,hp,hpq⟩ := hRef
  obtain ⟨b,hb⟩ := (projection_eq_iff R.val q p).mp hpq.symm
  let δ := l.equivalence.symm b
  have hδ : (δ : SL(2,ℝ)) • q = p := by
    have he := lift_action (Deck R.val) l δ q
    rw [l.equivalence.apply_symm_apply] at he
    exact he.symm.trans hb
  have hQδ : (δ : SL(2,ℝ)) • q ∈ axisLift l.group c δ := by
    obtain ⟨x,hx,rfl⟩ := hQ
    refine ⟨x,hx,?_⟩
    change (δ : SL(2,ℝ)) • x = (δ : SL(2,ℝ)) • ((1 : SL(2,ℝ)) • x)
    rw [one_smul]
  have hQδ' : (δ : SL(2,ℝ)) • q ∈ axisLift l.group d (δ*γ) := by
    obtain ⟨x,hx,rfl⟩ := hQ'
    refine ⟨x,hx,?_⟩
    change ((δ*γ : l.group) : SL(2,ℝ)) • x = (δ : SL(2,ℝ)) • ((γ : SL(2,ℝ)) • x)
    rw [Subgroup.coe_mul,mul_smul]
  refine ⟨δ,?_ ,?_⟩
  · let a := nativeShiftedPhysicalWaist R l c δ
    have hpA : p ∈ range a.axis := (nativeShiftedPhysicalWaist_range R l c δ).symm ▸ (hδ ▸ hQδ)
    have hAway : range a.axis ⊆ CutTree.cutOpen R.val K := by
      intro w hw
      have h : projection R.val w ∈ curveTrace a := mem_image_of_mem _ hw
      rw [←(nativeShiftedPhysicalWaist_trace_simple R l c δ hSC).1] at h
      obtain ⟨z,hz,hzw⟩ := hTraceC h
      change projection R.val w ∉ downstairsCut R.val K
      rw [←hzw]
      exact hz.1
    rw [componentRegion_eq_componentIn R.val K v ⟨p,hp.1⟩ hp.2]
    exact (isPreconnected_range a.isometry.continuous).subset_connectedComponentIn hpA hAway
  · let a := nativeShiftedPhysicalWaist R l d (δ*γ)
    have hpA : p ∈ range a.axis := (nativeShiftedPhysicalWaist_range R l d (δ*γ)).symm ▸ (hδ ▸ hQδ')
    have hAway : range a.axis ⊆ CutTree.cutOpen R.val K := by
      intro w hw
      have h : projection R.val w ∈ curveTrace a := mem_image_of_mem _ hw
      rw [←(nativeShiftedPhysicalWaist_trace_simple R l d (δ*γ) hSD).1] at h
      obtain ⟨z,hz,hzw⟩ := hTraceD h
      change projection R.val w ∉ downstairsCut R.val K
      rw [←hzw]
      exact hz.1
    rw [componentRegion_eq_componentIn R.val K v ⟨p,hp.1⟩ hp.2]
    exact (isPreconnected_range a.isometry.continuous).subset_connectedComponentIn hpA hAway

#print axioms nativeShiftedPhysicalWaist_trace_simple
#print axioms original_native_both_waists_lift_inside_coarse_chamber

end WP.V5.BoundaryRelabelProposal
