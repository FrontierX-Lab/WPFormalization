import Papers.WP.Proof.Local.GenuineCutFamily.Cusp
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspSlots
import Papers.WP.Proof.Topology.ActualFiniteCutGlobalCuspPartition

/-! A placed peripheral of the prescribed child and the named intrinsic
peripheral of the actual cut component are conjugate up to orientation
inside the actual cut stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Local.WPSource WP.V5.Local.CoreMarking WP.V5.GenuineChildCut WP.V5.Local.FN
open WP.V5.CutCoreDictionary WP.V5.CutComponentFamily WP.V5.ReindexedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral.ConjugateExponentProof WP.V5.ActualCutFibre
open WP.V5.Stage1.NativeQuotient WP.V5.Local.CosetUnfolding
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

universe u v w

section IntrinsicCusp

variable (B : BorderedGeometry.{u,v}) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))

local instance intrinsicCuspLiftDiscrete : DiscreteTopology l.group :=
  source_lift_discrete B.surface l
local instance intrinsicCuspLiftFree : IsCancelSMul l.group ℍ :=
  source_lift_free B.surface l

variable (F : Finset (Classes.Primitive l.group)) (z : ℍ) (hz : z ∈ cutOpen l.group F)

local notation "Δ" => sourceGroup B.surface h
local notation "Γ" => cutSurface Δ l F z
local notation "lH" => componentLift B h l F z
local notation "K" => pieceGroup l.group F z
local notation "inc" => Subgroup.inclusion (subgroupPSL_le Δ (cutStabilizer Δ l F z))

/-- Equality with the named ambient cusp already implies the labelled
conjugacy in the actual piece group. The cusp-class map is induced by
the same coherent matrices on both sides. -/
theorem native_piece_cusp_conjugacy_of_ambient_label
    (e : Deck Γ) (c : ParabolicCuspClass K)
    (he : pslConjugateOrInverse (inc e)
      (l.equivalence (cuspClassPrimitive l.group (finiteCutCuspClassMap l.group F z hz c)).val)) :
    pslConjugateOrInverse e ((lH).equivalence (cuspClassPrimitive K c).val) := by
  let q := (lH).equivalence.symm e
  let i := Subgroup.inclusion (pieceGroup_le l.group F z)
  let β := finiteCutCuspClassMap l.group F z hz c
  let a := cuspClassPrimitive l.group β
  have hq : l.equivalence (i q) = inc e := by
    apply Subtype.ext
    change (l.equivalence (i q) : PSL2) = (e : PSL2)
    calc
      _ = (QuotientGroup.mk (q : SL(2,ℝ)) : PSL2) := (l.projects (i q)).symm
      _ = ((lH).equivalence q : PSL2) := (lH).projects q
      _ = _ := congrArg Subtype.val ((lH).equivalence.apply_symm_apply e)
  obtain ⟨d,hd⟩ := pslConjugate_symm he
  let d₀ := l.equivalence.symm d
  have hRel : i q = d₀ * a.val * d₀⁻¹ ∨ i q = d₀ * a.val⁻¹ * d₀⁻¹ := by
    rcases hd with hd | hd
    · left
      apply l.equivalence.injective
      simpa only [hq,d₀,map_mul,map_inv,MulEquiv.apply_symm_apply] using hd
    · right
      apply l.equivalence.injective
      simpa only [hq,d₀,map_mul,map_inv,MulEquiv.apply_symm_apply] using hd
  let aInv : primitiveParabolics l.group := ⟨a.val⁻¹,inv_ne_one.mpr a.property.1,
    by simpa only [Subgroup.coe_inv,Axial.Uniqueness.trace_inv] using a.property.2.1,
    primitive_inverse a.val a.property.2.2⟩
  have hAM : i q ∈ primitiveParabolics l.group := by
    rcases hRel with hRel | hRel
    · rw [hRel]
      exact (GlobalFactory.conjugateParabolic l.group a d₀).property
    · rw [hRel]
      exact (GlobalFactory.conjugateParabolic l.group aInv d₀).property
  let qPrim : primitiveParabolics K :=
    ⟨q,⟨fun h => hAM.1 (by rw [h,map_one]), hAM.2.1,
      fun b m hm hp => hAM.2.2 (i b) m hm (by rw [← map_pow,hp])⟩⟩
  let w := promotePieceParabolic l.group F z hz qPrim
  have hW : w.val = i q := rfl
  have hCla' : (Quotient.mk (parabolicCuspSetoid l.group) a : ParabolicCuspClass l.group) =
      Quotient.mk (parabolicCuspSetoid l.group) w :=
    (parabolicCuspClass_eq_iff l.group a w).mpr ⟨d₀,hW.symm ▸ hRel⟩
  have hCla : (Quotient.mk (parabolicCuspSetoid l.group) w : ParabolicCuspClass l.group) = β :=
    hCla'.symm.trans (Quotient.out_eq β)
  have hLocal : (Quotient.mk (parabolicCuspSetoid K) qPrim : ParabolicCuspClass K) = c :=
    finiteCutCuspClassMap_injective l.group F z hz hCla
  have hLocal' : (Quotient.mk (parabolicCuspSetoid K) qPrim : ParabolicCuspClass K) =
      Quotient.mk (parabolicCuspSetoid K) (cuspClassPrimitive K c) :=
    hLocal.trans (Quotient.out_eq c).symm
  obtain ⟨b,hb | hb⟩ := (parabolicCuspClass_eq_iff K qPrim (cuspClassPrimitive K c)).mp hLocal'
  · refine ⟨(lH).equivalence b,Or.inl ?_⟩
    simpa only [qPrim,q,map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg (lH).equivalence hb
  · refine ⟨(lH).equivalence b,Or.inr ?_⟩
    simpa only [qPrim,q,map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg (lH).equivalence hb

end IntrinsicCusp

section Readout

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W₀ : ClassicalWPSource SB)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local instance cuspReadoutDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group :=
  source_lift_discrete (A.model g n X).surface _
local instance cuspReadoutFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ :=
  source_lift_free (A.model g n X).surface _

variable (hg : Stable g n) (p : ActualPoint A hcA β D W)
  (a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D W p) D)
  (c : Fin (actualDescriptor A hcA β D W p).components)

local notation "B" => A.model g n p.1
local notation "hComplete" => hcA g n p.1
local notation "hReg" => SB.regularity g n hg p.1
local notation "l" => chosenSourceLift (A.model g n p.1).surface
local notation "κ" => nativeTuple B hComplete l p.2.val
local notation "hInjective" => nativeTuple_injective B hComplete l p.2.val
local notation "hSimple" => nativeTuple_simple B hComplete l p.2.val
local notation "hDisjoint" => nativeTuple_disjoint B hComplete l p.2.val
local notation "N" => actualPiece A hcA β D W p c
local notation "Γ" => componentGroup B hComplete hReg l κ hInjective hSimple hDisjoint (β p.1) c
local notation "x" => (actualLengths A hcA β D W p).val
local notation "v" => a.vertexEquiv c
local notation "S" => pieceReference W₀ D st v

/-- The recorded boundary index is the original cusp's prescribed slot,
transported along its exact vertex equality. -/
theorem targetBoundaryIndex_prescribedCuspSlot
    (k : {i : Fin n // (actualDescriptor A hcA β D W p).cuspVertex i = c})
    (hk : D.cuspVertex k.val = v) :
    targetBoundaryIndex A hcA β D W p a c (Sum.inl k) =
      Fin.cast (congrArg D.boundaryCount hk) (prescribedCuspSlot D k.val) := by
  have hCast (j : Fin n) (b : Fin D.components) (h : D.cuspVertex j = b) :
      Fin.cast (congrArg D.boundaryCount h) (prescribedCuspSlot D j) =
        Fintype.equivFin (D.Boundary b) (Sum.inl ⟨j,h⟩) := by
    subst b
    rfl
  exact (hCast k.val v hk).symm

/-- The `hCusp` hypothesis in the actual piece readout follows directly
from the physical ambient source cusp label of the placed generator. -/
theorem actual_reindexed_piece_cusp_of_transported_labels
    (ρ : PieceRepresentation W₀ D st x v) (Q : PSL2)
    (hQ : (BorderedWP.markedImage ρ).val.group.map (MulAut.conj Q).toMonoidHom = (Γ).val.group)
    (j : Fin (N).model.cusps) :
    let F := MarkedCut.orderedCut (l).group κ
    let k := cuspEquiv B hComplete l κ hInjective hSimple hDisjoint (β p.1) c j
    let z := componentPoint B hComplete l κ hInjective hSimple hDisjoint (β p.1) c
    let i := targetBoundaryIndex A hcA β D W p a c (Sum.inl k)
    let e : Deck (BorderedWP.markedImage ρ) := ⟨ρ.val.hom ((S).generator i), ⟨(S).generator i,rfl⟩⟩
    let ePlaced := conjugateDeckEquiv (BorderedWP.markedImage ρ) Γ Q hQ e
    let A₀ := sourceGroup (B).surface hReg
    pslConjugateOrInverse
      (Subgroup.inclusion (subgroupPSL_le A₀ (cutStabilizer A₀ l F z)) ePlaced)
      ((l).equivalence (cuspClassPrimitive (l).group (β p.1 k.val)).val) →
    pslConjugateOrInverse ePlaced
      ((componentCusps B hComplete hReg l κ hInjective hSimple hDisjoint (β p.1) c).generator j) := by
  intro F k z i e ePlaced A₀ hAmb
  let cv := (MarkedCut.componentEquiv (l).group κ hInjective hSimple hDisjoint
    (source_lift_finite_area (B).surface hComplete l) (β p.1)).symm c
  let hz := GlobalFactory.lift_mem (l).group F cv
  let ν := GlobalFactory.intrinsicCuspIndex (l).group F
    (MarkedCut.orderedCut_simple (l).group κ hSimple)
    (MarkedCut.orderedCut_disjoint (l).group κ hDisjoint)
    (source_lift_finite_area (B).surface hComplete l) cv j
  have hLabel : (β p.1) k.val = finiteCutCuspClassMap (l).group F z hz ν :=
    cusp_label_class B hComplete l κ hInjective hSimple hDisjoint (β p.1) c j
  exact native_piece_cusp_conjugacy_of_ambient_label B hReg l F z hz ePlaced ν
    (hLabel ▸ hAmb)

end Readout
end WP.V5.Stage1.DisjointCarriers
