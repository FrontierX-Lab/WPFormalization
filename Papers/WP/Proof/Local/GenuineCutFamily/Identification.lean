import Papers.WP.Proof.Local.GenuineCutFamily.Cusp

/-! Every primitive boundary and every ORIGINAL ambient cusp label is
identified on the SAME physical component, using the actual marking.
The final source identification is constructed below, never assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ReindexedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.CoreMarking WP.V5.CutCoreDictionary WP.V5.CutComponentFamily
open WP.V5.Local.CosetUnfolding WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.NativeCoordinates
open WP.V5.ActualCutFibre WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut ConvexDomain FiniteCut.OriginalBD WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance identifyDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance identifyFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {k n:ℕ} (κ:Fin k→Classes.Primitive l.group) (hi:Function.Injective κ)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (beta:Fin n≃ParabolicCuspClass l.group)
local notation "D"=>cutData B hc l κ hi hs hd beta
variable (E:MulticurveCutData n k)
  (a:MulticurveCutData.Isomorphism (cutData B hc l κ hi hs hd beta) E)
  (c:Fin (cutData B hc l κ hi hs hd beta).components)

theorem marked_boundary_class (R:CofiniteSurfaceGroup)
    (P0:PeripheralSystem R.val (E.boundaryCount (a.vertexEquiv c)))
    (M:CoreMarking R (componentGroup B hc h l κ hi hs hd beta c)
      (WP.V5.Local.CuspLabels.reindexPeripheral P0 (componentSlots B hc l κ hi hs hd beta E a c))
      (componentCusps B hc h l κ hi hs hd beta c) (componentBoundaries B hc h l κ hi hs hd beta c))
    (x:Fin k→ℝ) (rho:MarkedRepresentation P0 (E.boundaryLengths x (a.vertexEquiv c)))
    (hRho:rho.val=M.representation) (j:Fin (pieceAt B hc l κ hi hs hd beta c).model.boundaries) :
    SameBoundaryDeckClass (pieceAt B hc l κ hi hs hd beta c).model.surface
      (((pieceAt B hc l κ hi hs hd beta c).model.curves.representative
        ((pieceAt B hc l κ hi hs hd beta c).boundary.curve j)).deck:DeckIsometry)
      (rho.val.hom (P0.generator (componentSlots B hc l κ hi hs hd beta E a c
        (Fin.natAdd (pieceAt B hc l κ hi hs hd beta c).model.cusps j)))):=by
  let FN:=MarkedCut.orderedCut l.group κ
  let hSN:=MarkedCut.orderedCut_simple l.group κ hs
  let hDN:=MarkedCut.orderedCut_disjoint l.group κ hd
  let v:=(MarkedCut.componentEquiv l.group κ hi hs hd (source_lift_finite_area B.surface hc l) beta).symm c
  let z:=GlobalFactory.lift l.group FN v
  let hz:=GlobalFactory.lift_mem l.group FN v
  let Gamma:=componentGroup B hc h l κ hi hs hd beta c
  let Q:=pieceAt B hc l κ hi hs hd beta c
  let e:=componentSlots B hc l κ hi hs hd beta E a c
  let q:=M.equivalence ((WP.V5.Local.CuspLabels.reindexPeripheral P0 e).generator (Fin.natAdd Q.model.cusps j))
  let g:=((componentBoundaries B hc h l κ hi hs hd beta c).axis j).deck
  let b:Q.model.surface.Γ:=(Q.model.curves.representative (Q.boundary.curve j)).deck
  have hSub:Gamma.val.group ≤ sourceDeck Q.model.surface:=by
    change (cutSurface (sourceGroup B.surface h) l FN z).val.group ≤
      sourceDeck (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) FN hSN hDN z hz)
    rw [actual_sourceDeck (sourceGroup B.surface h) l FN z (source_lift_finite_area B.surface hc l) hSN hDN hz]
  have hb:(b:DeckIsometry)=pslToIsometryHom (g:PSL2):=
    (native_boundary_deck B hc h l FN hSN hDN z hz j).symm
  have he:=sameBoundary_of_pslConjugate Q.model.surface Gamma hSub q g b hb (M.boundary_labels j)
  have hq:(q:PSL2)=rho.val.hom (P0.generator (e (Fin.natAdd Q.model.cusps j))):=by
    rw [hRho]
    rfl
  exact (congrArg (SameBoundaryDeckClass Q.model.surface (b:DeckIsometry)) hq).mp he

theorem marked_cusp_class (R:CofiniteSurfaceGroup)
    (P0:PeripheralSystem R.val (E.boundaryCount (a.vertexEquiv c)))
    (M:CoreMarking R (componentGroup B hc h l κ hi hs hd beta c)
      (WP.V5.Local.CuspLabels.reindexPeripheral P0 (componentSlots B hc l κ hi hs hd beta E a c))
      (componentCusps B hc h l κ hi hs hd beta c) (componentBoundaries B hc h l κ hi hs hd beta c))
    (x:Fin k→ℝ) (rho:MarkedRepresentation P0 (E.boundaryLengths x (a.vertexEquiv c)))
    (hRho:rho.val=M.representation) (j:Fin (pieceAt B hc l κ hi hs hd beta c).model.cusps) :
    SameBoundaryDeckClass B.surface
      (pslToIsometryHom (rho.val.hom (P0.generator (componentSlots B hc l κ hi hs hd beta E a c
        (Fin.castAdd (pieceAt B hc l κ hi hs hd beta c).model.boundaries j)))))
      (l.equivalence (cuspClassPrimitive l.group (beta (cuspEquiv B hc l κ hi hs hd beta c j).val)).val:PSL2):=by
  let FN:=MarkedCut.orderedCut l.group κ
  let hSN:=MarkedCut.orderedCut_simple l.group κ hs
  let hDN:=MarkedCut.orderedCut_disjoint l.group κ hd
  let v:=(MarkedCut.componentEquiv l.group κ hi hs hd (source_lift_finite_area B.surface hc l) beta).symm c
  let z:=GlobalFactory.lift l.group FN v
  let hz:=GlobalFactory.lift_mem l.group FN v
  let nu:=GlobalFactory.intrinsicCuspIndex l.group FN hSN hDN (source_lift_finite_area B.surface hc l) v
  let Gamma:=componentGroup B hc h l κ hi hs hd beta c
  let Ambient:=sourceGroup B.surface h
  let hInc:Gamma.val.group ≤ Ambient.val.group:=subgroupPSL_le Ambient (cutStabilizer Ambient l FN z)
  let e:=componentSlots B hc l κ hi hs hd beta E a c
  let Q:=pieceAt B hc l κ hi hs hd beta c
  let q:=M.equivalence ((WP.V5.Local.CuspLabels.reindexPeripheral P0 e).generator (Fin.castAdd Q.model.boundaries j))
  let g:= (componentCusps B hc h l κ hi hs hd beta c).generator j
  let out:Deck Ambient:=l.equivalence (cuspClassPrimitive l.group (beta (cuspEquiv B hc l κ hi hs hd beta c j).val)).val
  have hClass:finiteCutCuspClassMap l.group FN z hz (nu j)=beta (cuspEquiv B hc l κ hi hs hd beta c j).val:=
    (cusp_label_class B hc l κ hi hs hd beta c j).symm
  have hg:pslConjugateOrInverse (Subgroup.inclusion hInc g) out:=by
    have hp:=promoted_cusp_conjugacy B h l FN z hz (nu j)
    rw [hClass] at hp
    exact hp
  have hqg:=pslConjugate_inclusion hInc (M.cusp_labels j)
  have hqo:pslConjugateOrInverse (Subgroup.inclusion hInc q) out:=pslConjugate_trans hqg hg
  let b:B.surface.Γ:=⟨pslToIsometryHom (Subgroup.inclusion hInc q:PSL2),(Subgroup.inclusion hInc q).property⟩
  have he:=sameBoundary_of_pslConjugate B.surface Ambient le_rfl out (Subgroup.inclusion hInc q) b rfl (pslConjugate_symm hqo)
  have hq:(Subgroup.inclusion hInc q:PSL2)=
      rho.val.hom (P0.generator (e (Fin.castAdd Q.model.boundaries j))):=by
    rw [Subgroup.coe_inclusion,hRho]
    rfl
  have hb:(b:DeckIsometry)=pslToIsometryHom (rho.val.hom (P0.generator (e (Fin.castAdd Q.model.boundaries j)))):=
    congrArg pslToIsometryHom hq
  exact (congrArg (fun b:DeckIsometry=>SameBoundaryDeckClass B.surface b (out:PSL2)) hb).mp he
end WP.V5.ReindexedCut
