import Papers.WP.Proof.Local.DisjointCarriers.SewnCoreCoordinates
import Papers.WP.Proof.Local.GenuineCutFamily.Family
import Papers.WP.Proof.Local.ActualNativeCutFibre.Conjugacy

/-! A prescribed bordered representation on an original cut component.
A single oriented holonomy placement supplies the intrinsic metric, volume,
positive half-sides and original parabolic labels of the prescribed point. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Local.WPSource WP.V5.Local.CoreMarking WP.V5.GenuineChildCut
open WP.V5.CutCoreDictionary WP.V5.CutComponentFamily WP.V5.ReindexedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral.ConjugateExponentProof WP.V5.ActualCutFibre
open WP.V5.Stage1.NativeQuotient WP.V5.Local.CosetUnfolding
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local instance sewnReadoutDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group :=
  source_lift_discrete (A.model g n X).surface _
local instance sewnReadoutFree (X : G.Moduli g n (fun _ => 0)) :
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
local notation "L" => D.boundaryLengths x v
local notation "S" => pieceReference W₀ D st v

/-- Placing the prescribed labelled bordered holonomy in the physical
component identifies its whole original moduli point. The corresponding
cut coordinates and area-preserving isometry are constructed in the proof. -/
theorem actual_reindexed_piece_identification_of_placed_holonomy
    (Y : G.Moduli (D.genus v) (D.boundaryCount v) L)
    (ρ : PieceRepresentation W₀ D st x v)
    (m : SL2Lift (Deck (BorderedWP.markedImage ρ))) (Q : PSL2)
    (hQ : (BorderedWP.markedImage ρ).val.group.map (MulAut.conj Q).toMonoidHom = (Γ).val.group)
    (hY : (Slices.typeSource _ _ (st v)).toOriginal L
      (cutLengthFace D (actualLengths A hcA β D W p) v).nonnegative (BorderedWP.toModuli ρ) = Y)
    (hBoundary : ∀ j : Fin (N).model.boundaries,
      let i := targetBoundaryIndex A hcA β D W p a c (Sum.inr (actualHalfSide A hcA β D W p c j))
      let e : Deck (BorderedWP.markedImage ρ) := ⟨ρ.val.hom ((S).generator i), ⟨(S).generator i,rfl⟩⟩
      pslConjugateOrInverse (conjugateDeckEquiv (BorderedWP.markedImage ρ) Γ Q hQ e)
        ((componentBoundaries B hComplete hReg l κ hInjective hSimple hDisjoint (β p.1) c).axis j).deck)
    (hCusp : ∀ j : Fin (N).model.cusps,
      let k := cuspEquiv B hComplete l κ hInjective hSimple hDisjoint (β p.1) c j
      let i := targetBoundaryIndex A hcA β D W p a c (Sum.inl k)
      let e : Deck (BorderedWP.markedImage ρ) := ⟨ρ.val.hom ((S).generator i), ⟨(S).generator i,rfl⟩⟩
      pslConjugateOrInverse (conjugateDeckEquiv (BorderedWP.markedImage ρ) Γ Q hQ e)
        ((componentCusps B hComplete hReg l κ hInjective hSimple hDisjoint (β p.1) c).generator j)) :
    ReindexedPieceIdentification A hcA β D W W₀ Slices st p a c Y := by
  let F := MarkedCut.orderedCut (l).group κ
  let hS := MarkedCut.orderedCut_simple (l).group κ hSimple
  let hD := MarkedCut.orderedCut_disjoint (l).group κ hDisjoint
  let k := (MarkedCut.componentEquiv (l).group κ hInjective hSimple hDisjoint
    (source_lift_finite_area (B).surface hComplete l) (β p.1)).symm c
  let z := GlobalFactory.lift (l).group F k
  let hz := GlobalFactory.lift_mem (l).group F k
  let E : CoreCoordinateRealization (N).model.surface Γ :=
    liftedNativeCutCoreCoordinates B hComplete hReg l F hS hD z hz
  let C := E.preconjugate (quotientGeometrySpecification_of_lift (BorderedWP.markedImage ρ) m) Q hQ
  have hCoord : C.coordinate = Q := by
    change 1*Q = Q
    exact one_mul Q
  have hx : x = sourceEdgeLengths B hComplete l κ := by
    funext i
    change (B).curves.length (p.2.val.val i) = (B).curves.length
      ((primitiveEquiv (B).surface hComplete (B).curves l).symm
        (primitiveEquiv (B).surface hComplete (B).curves l (p.2.val.val i)))
    rw [Equiv.symm_apply_apply]
  refine ⟨ρ,C,hY, (pieceAt_genus B hComplete l κ hInjective hSimple hDisjoint (β p.1) c).trans
    (a.genus_eq c).symm, ?_, ?_⟩
  · intro j
    have hslot := componentSlots_halfside B hComplete l κ hInjective hSimple hDisjoint
      (β p.1) D a c j
    change componentSlots B hComplete l κ hInjective hSimple hDisjoint (β p.1) D a c
      (Fin.natAdd (N).model.cusps j) =
        targetBoundaryIndex A hcA β D W p a c (Sum.inr (actualHalfSide A hcA β D W p c j)) at hslot
    constructor
    · rw [hx, ← hslot]
      calc
        _ = WP.V5.Spectral.carrierBoundaryLengths (N).model.cusps
          (sourceBoundaryPeriods B hComplete l κ hInjective hSimple hDisjoint (β p.1) c)
          (Fin.natAdd (N).model.cusps j) :=
          congrFun (componentSlots_lengths B hComplete l κ hInjective hSimple hDisjoint (β p.1) D a c) _
        _ = _ := by rw [WP.V5.Spectral.carrierBoundaryLengths, Fin.append_right]; rfl
    · let b := ((N).model.curves.representative ((N).boundary.curve j)).deck
      have hSub : (Γ).val.group ≤ sourceDeck (N).model.surface := by
        change (cutSurface (sourceGroup (B).surface hReg) l F z).val.group ≤
          sourceDeck (finiteCutQuotientSurface (l).group (source_lift_finite_area (B).surface hComplete l) F hS hD z hz)
        rw [actual_sourceDeck (sourceGroup (B).surface hReg) l F z
          (source_lift_finite_area (B).surface hComplete l) hS hD hz]
      have hb := (native_boundary_deck B hComplete hReg l F hS hD z hz j).symm
      rw [hCoord]
      exact sameBoundary_of_pslConjugate (N).model.surface Γ hSub _ _ b hb (hBoundary j)
  · intro j
    let i : Fin (N).model.cusps :=
      (cuspEquiv B hComplete l κ hInjective hSimple hDisjoint (β p.1) c).symm j
    have hi : cuspEquiv B hComplete l κ hInjective hSimple hDisjoint (β p.1) c i = j :=
      Equiv.apply_symm_apply _ j
    let nu := GlobalFactory.intrinsicCuspIndex (l).group F hS hD
      (source_lift_finite_area (B).surface hComplete l) k
    let Ambient := sourceGroup (B).surface hReg
    have hInc : (Γ).val.group ≤ Ambient.val.group := subgroupPSL_le Ambient (cutStabilizer Ambient l F z)
    have hGeom := promoted_cusp_conjugacy B hReg l F z hz (nu i)
    have hLabel : finiteCutCuspClassMap (l).group F z hz (nu i) = β p.1 j.val := by
      rw [← hi]
      exact (cusp_label_class B hComplete l κ hInjective hSimple hDisjoint (β p.1) c i).symm
    rw [hLabel] at hGeom
    have hClass := pslConjugate_trans (pslConjugate_inclusion hInc (hCusp i)) hGeom
    rw [hCoord]
    have eIndex : targetBoundaryIndex A hcA β D W p a c
        (Sum.inl (cuspEquiv B hComplete l κ hInjective hSimple hDisjoint (β p.1) c i)) =
        targetBoundaryIndex A hcA β D W p a c (Sum.inl j) :=
      congrArg (fun s => targetBoundaryIndex A hcA β D W p a c (Sum.inl s)) hi
    have hRead := sameBoundary_of_pslConjugate (B).surface Ambient le_rfl _ _
      ⟨pslToIsometryHom (_ : PSL2), (Subgroup.inclusion hInc _).property⟩ rfl (pslConjugate_symm hClass)
    simpa only [Subgroup.coe_inclusion, conjugateDeckEquiv_coe, eIndex] using hRead

end WP.V5.Stage1.DisjointCarriers
