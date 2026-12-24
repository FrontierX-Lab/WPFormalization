import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTorusOrbit

/-! The two free generators determine the stabilizer action on a chamber. -/

noncomputable section
set_option autoImplicit false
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
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}

namespace Trinion.Single

open FreeGroup (of)

local notation "Γ" => Subtype.val (Fixed.Source S)
variable (K : NeckCut S 1 w)

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements


variable (hr : pantsDimension S.g S.n = 1) (hn : S.n = 1)
variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]


variable (P : Planted K)

theorem pair_inner (f : S.M.geometricAut)
    (h : mappingClassOf S.P S.M f • label P.root P.secondWord = label P.root P.secondWord) :
    ∃ d : Deck Γ, ∀ z : Deck Γ, z • P.v = P.v → f.val z = d * z * d⁻¹ := by
  rw [smul_label,eq_comm,label_eq] at h
  obtain ⟨d,ha,hb⟩ := h
  let B := (CutTree.componentStabilizer Γ K.axis P.v).subtype.comp P.B.toMonoidHom
  have he : f.val.toMonoidHom.comp B = (MulAut.conj d).toMonoidHom.comp B := by
    apply FreeGroup.ext_hom
    rintro (_|_)
    · exact hb
    exact ha
  refine ⟨d,fun z hz => ?_⟩
  let u : CutTree.componentStabilizer Γ K.axis P.v := ⟨z,hz⟩
  obtain ⟨x,hx⟩ := P.B.surjective u
  have hx' : B x = z := congrArg Subtype.val hx
  rw [← hx']
  exact DFunLike.congr_fun he x

theorem base_noncyclic : ¬ IsCyclic (CutTree.componentStabilizer Γ K.axis P.v) := by
  obtain ⟨M⟩ := frame
  exact original_marked_chamber_stabilizer_noncyclic Γ K.axis P.v model.Source
    (M.B.symm.trans P.B)

include hr hn l P in
theorem noncyclic (v : Vertex Γ K.axis) :
    ¬ IsCyclic (CutTree.componentStabilizer Γ K.axis v) := by
  intro h
  obtain ⟨d,rfl⟩ := unique_vertex K hr hn l P.v v
  let H := CutTree.componentStabilizer Γ K.axis P.v
  let L := CutTree.componentStabilizer Γ K.axis (d • P.v)
  let F := (MulAut.conj d).toMonoidHom.comp H.subtype
  have ht (x : H) : F x ∈ L := by
    change (d * x.val * d⁻¹) • (d • P.v) = d • P.v
    have he : x.val • P.v = P.v := x.property
    rw [mul_smul,inv_smul_smul,mul_smul,he]
  let f := F.codRestrict L ht
  have inj : Injective f := fun _ _ he => Subtype.ext
    ((MulAut.conj d).injective (congrArg Subtype.val he))
  exact base_noncyclic K P (isCyclic_of_injective f inj)


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
