import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanWaistBasis
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReferenceOneCuffSeparating
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourEndedSingletonCutDescriptor

/-! Place both four-puncture trinion bases on the physical cuff stabilizers. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (K : Full S)
namespace Full
open Trinion WP.V5.Local.Statements


open FreeGroup (of)
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

theorem physical_vertex {R : SurfaceGroup} (a : Fin 1 → PSLAxis R)
    (s : FN.CutComponent (a 0)) : ∃ v : Vertex R a,
      CutTree.componentStabilizer R a v = FN.componentStabilizer (a 0) s := by
  have h : CutTree.cutOpen R a = FN.cutComplement (a 0) :=
    (congrArg (CutTree.cutOpen R) (show a = (fun _ : Fin 1 => a 0) from
      funext fun i => congrArg a (Subsingleton.elim i 0))).trans
        (singleton_physical_cutOpen R _)
  let e : FN.CutPoint (a 0) ≃ₜ CutTree.CutPoint R a := Homeomorph.setCongr h.symm
  let f := e.continuous.connectedComponentsMap
  have hf : Injective f := by
    intro c d he
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    exact congrArg e.symm.continuous.connectedComponentsMap he
  have he : CutTree.componentRegion R a (f s) = FN.componentRegion (a 0) s := by
    ext x
    constructor
    · rintro ⟨hp, hx⟩
      refine ⟨e.symm ⟨x, hp⟩, hf ?_, rfl⟩
      exact (congrArg ConnectedComponents.mk (e.apply_symm_apply ⟨x, hp⟩)).trans hx
    rintro ⟨p, hp, rfl⟩
    exact ⟨(e p).property, congrArg f hp⟩
  refine ⟨f s, ?_⟩
  ext d
  rw [mem_componentStabilizer_iff_region, he]
  rfl

abbrev fourSurface : Fixed := ⟨0, 4, by decide, 0, fun _ => le_rfl⟩

local notation "S₄" => fourSurface
local notation "Γ" => fourSurface.Source.val
local instance : NeZero (pantsDimension fourSurface.g fourSurface.n) := ⟨by decide⟩

variable (E : Full fourSurface) (μ : SL2Lift (Deck fourSurface.Source.val))
  [DiscreteTopology μ.group] [IsCancelSMul μ.group ℍ]

theorem unique_half (c : Fin (E.data μ).components) :
    ∃ s : Fin 2, (E.data μ).edgeVertex (0, s) = c ∧
      ∀ t, (E.data μ).edgeVertex t = c → t = (0, s) := by
  let κ := prescribedNativeTuple Γ μ E.axis
  have h := prescribedNativeTuple_simple_disjoint Γ μ E.axis E.simple
  have hf := actual_reference_native_finite_area (S₄).Source μ
  let β := peripheralCuspClassEquiv Γ μ (S₄).P
  have hc := cut_connected μ.group κ h.1 h.2.1 h.2.2 hf β
  have he := cut_euler μ.group κ h.1 h.2.1 h.2.2 hf β
  have hg := actual_reference_geometricGenus (S₄).Source μ hf (S₄).P (actualWPPants 0 4 (S₄).hs)
  change (completeBorderedGeometry μ.group hf).genus = 0 at hg
  rw [hg] at he
  obtain ⟨u, hu, _, _⟩ := four_ended_singleton_cut_descriptor (E.data μ) hc he
    (cut_stable μ.group κ h.1 h.2.1 h.2.2 hf β)
  obtain ⟨s, rfl⟩ := u.surjective c
  refine ⟨s, (hu s).symm, ?_⟩
  rintro ⟨i, k⟩ hh
  have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst i
  exact Prod.ext rfl (u.injective ((hu k).trans hh))

theorem four_waist (s : FN.CutComponent (E.axis 0))
    (hs : (E.axis 0).deck ∈ FN.componentStabilizer (E.axis 0) s) :
    ∃ B : FreeGroup Bool ≃* FN.componentStabilizer (E.axis 0) s,
      ((B (of false)).val = (E.axis 0).deck ∨ (B (of false)).val = (E.axis 0).deck⁻¹) ∧
      Peripheral (S₄).P (B (of true)).val ∧
      Peripheral (S₄).P (B (of false * of true)).val := by
  let μ := classicalLift (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology μ.group := classicalLift_discrete (Deck Γ) (Γ).property.2
  let _ : IsCancelSMul μ.group ℍ := classicalLift_free (Deck Γ) (Γ).property.2
  obtain ⟨v, hv⟩ := physical_vertex E.axis s
  obtain ⟨j, hj, hu⟩ := unique_half E μ (E.locate μ v)
  rw [← hv] at hs ⊢
  exact aligned_waist μ E v (by decide) (0, j) hj hu hs

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
