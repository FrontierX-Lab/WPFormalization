import Papers.WP.Proof.Local.DisjointCarriers.SewnPieceBoundaryReadout
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedWPMarkedWindowOriginalChildren
import Papers.WP.Proof.Local.DisjointCarriers.MarkedFactorySignedWall
import Papers.WP.Proof.Local.DisjointCarriers.MarkedCutFactoryTransport
import Papers.WP.Proof.Local.DisjointCarriers.SewnPieceCuspReadout
import Papers.WP.Proof.Local.DisjointCarriers.SewnMarkedBoundaryReadout
import Papers.WP.Proof.Local.DisjointCarriers.PlacedPrescribedBoundaryAxis

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
open Set
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.ActualCutFibre
open WP.V5.Local.CoreCover WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (hc : CompleteAmbient A)
  {S : SourceBundle A hc} (W₀ : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ i, Stable (D.genus i) (D.boundaryCount i))

open WP.V5.CutComponentFamily WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Local.BasedCarrier WP.V5.Spectral.ConjugateExponentProof
open WP.V5.ReindexedCut WP.V5.Local.CosetUnfolding
open FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory

/-- Cutting the original sewn WP point reads back the prescribed marked
child tuple. One original factory placement supplies every cusp and
positive cuff of each child. -/
theorem exists_original_wp_window_with_reindexed_children_of_original_children
    (hg : Stable g n)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (root : Fin D.components) (x : PositiveLengths r) (τ : Fin r → ℝ)
    (W : ℝ) (hW : ∀ e, x.val e ≤ W)
    (Y : PieceTuple (G := G) D x.val) :
    ∃ (p : ActualPoint A hc β D W) (a : (actualDescriptor A hc β D W p).Isomorphism D)
      (hLength : actualLengths A hc β D W p = x),
      ∀ c, ReindexedPieceIdentification A hc β D W W₀ Slices st p a c
        ((hLength.symm ▸ Y) (a.vertexEquiv c)) := by
  obtain ⟨ρ,p,a,Q,z,hLen,hz,hPieces,hWalls,hCusps,_hTwist⟩ :=
    exists_original_wp_window_with_prescribed_marked_walls_of_original_children A hc W₀ Slices D st
      hg β hLabels hConn hEuler root x τ W hW Y
  subst x
  refine ⟨p,a,rfl,?_⟩
  intro c
  let i := a.vertexEquiv c
  let B := A.model g n p.1
  let hComplete := hc g n p.1
  let hReg := S.regularity g n hg p.1
  let Δ := S.group g n hg p.1
  let l := chosenSourceLift B.surface
  let _ : DiscreteTopology l.group := source_lift_discrete B.surface l
  let _ : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let κ := nativeTuple B hComplete l p.2.val
  let hi := nativeTuple_injective B hComplete l p.2.val
  let hs := nativeTuple_simple B hComplete l p.2.val
  let hd := nativeTuple_disjoint B hComplete l p.2.val
  let hf := source_lift_finite_area B.surface hComplete l
  let K := orderedCut l.group κ
  let E := MarkedCut.componentEquiv l.group κ hi hs hd hf (β p.1)
  let z₀ := z i
  let V := factoryVertex l.group K z₀ (hz i)
  let w := componentPoint B hComplete l κ hi hs hd (β p.1) c
  let Γ := componentGroup B hComplete hReg l κ hi hs hd (β p.1) c
  let N := actualPiece A hc β D W p c
  let d := factoryTransporter l.group K z₀ (hz i)
  let g : Deck Δ := l.equivalence d
  let R : PSL2 := (g : PSL2) * Q i
  have hV : V = E.symm c := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (hPieces i).2.1.trans (a.vertexEquiv.symm_apply_apply c)
  have hw : GlobalFactory.lift l.group K V = w :=
    congrArg (GlobalFactory.lift l.group K) hV
  have hFactory := (original_factory_domain_and_group Δ l K z₀ (hz i)).2
  have hR : (Deck (BorderedWP.markedImage (ρ i))).map (MulAut.conj R).toMonoidHom = Deck Γ := by
    have hComp : (MulAut.conj (g : PSL2)).toMonoidHom.comp (MulAut.conj (Q i)).toMonoidHom =
        (MulAut.conj R).toMonoidHom := by
      ext b
      change (g : PSL2) * (Q i * b * (Q i)⁻¹) * (g : PSL2)⁻¹ =
        ((g : PSL2) * Q i) * b * ((g : PSL2) * Q i)⁻¹
      group
    change _ = Deck (cutSurface Δ l K w)
    rw [← hw,← hComp,← Subgroup.map_map,(hPieces i).2.2.2]
    exact hFactory
  let Dref := pieceReference W₀ D st i
  let Child := BorderedWP.markedImage (ρ i)
  let TChild := conjugateDeckEquiv Child Γ R hR
  refine actual_reindexed_piece_identification_of_placed_holonomy A hc W₀ Slices D W β st hg
    p a c (Y i) (ρ i) (surfaceLift Child) R hR (hPieces i).1 ?_ ?_
  · intro j
    let k := actualHalfSide A hc β D W p c j
    let e := k.val.1
    let j₀ := if a.flip e then k.val.2.rev else k.val.2
    have hk : D.edgeVertex (e,j₀) = i := by
      exact (a.edge_eq e k.val.2).symm.trans (congrArg a.vertexEquiv k.property)
    obtain ⟨δ,hWall,hFront,hSign⟩ := hWalls e j₀
    change axisLift l.group (κ e) δ =
      (Homeomorph.smul (Q (D.edgeVertex (e,j₀)))) '' axisSet
        (prescribedCuffDeck W₀ D st (actualLengths A hc β D W p) ρ e j₀) at hWall
    rw [hk] at hWall
    change axisLift l.group (κ e) δ ⊆ frontier (pieceDomain l.group K (z (D.edgeVertex (e,j₀)))) at hFront
    rw [hk] at hFront
    have hTransport := factory_signed_wall_transport l.group K z₀ (hz i) (κ e)
      (orderedCutEquiv l.group κ hi e).property δ hFront
    have hAxis' : axisLift l.group (κ e) (d * δ) =
        (Homeomorph.smul R) '' axisSet
          (prescribedCuffDeck W₀ D st (actualLengths A hc β D W p) ρ e j₀) := by
      rw [hTransport.1, hWall, image_image]
      exact image_congr fun y _ => by
        change d • (Q i • y) = ((g : PSL2) * Q i) • y
        rw [mul_smul]
        exact (lift_action (Deck Δ) l d (Q i • y)).symm
    have hFront' : axisLift l.group (κ e) (d * δ) ⊆ frontier (pieceDomain l.group K w) := by
      rw [← hw]
      exact hTransport.2.1
    have hLabel : k.val = (e,finTwoEquiv.symm (cutLiftSide l.group w (κ e) (d * δ))) := by
      change finTwoEquiv.symm (cutLiftSide l.group (z (D.edgeVertex (e,j₀))) (κ e) δ) =
        (if a.flip e then j₀.rev else j₀) at hSign
      rw [hk] at hSign
      rw [← hw,hTransport.2.2,hSign]
      refine Prod.ext ?_ ?_
      · rfl
      · dsimp only [j₀]
        cases a.flip e <;> simp
    exact actual_reindexed_piece_boundary_of_signed_lift A hc W₀ D W β st hg
      p a c ρ R hR j (d * δ) hFront' hLabel hAxis'
  · intro j
    apply actual_reindexed_piece_cusp_of_transported_labels A hc W₀ D W β st hg p a c (ρ i) R hR j
    let k := WP.V5.Stage1.OriginalMarkedCut.cuspEquiv B hComplete l κ hi hs hd (β p.1) c j
    let s := targetBoundaryIndex A hc β D W p a c (Sum.inl k)
    have hk : D.cuspVertex k.val = i :=
      (a.cusp_eq k.val).symm.trans (congrArg a.vertexEquiv k.property)
    have hs' := targetBoundaryIndex_prescribedCuspSlot A hc D W β p a c k hk
    have hOriginal (u : Fin n) (v : Fin D.components) (h : D.cuspVertex u = v) :
        (ρ v).val.hom ((pieceReference W₀ D st v).generator
          (Fin.cast (congrArg D.boundaryCount h) (prescribedCuspSlot D u))) =
        (ρ (D.cuspVertex u)).val.hom
          ((pieceReference W₀ D st (D.cuspVertex u)).generator (prescribedCuspSlot D u)) := by
      subst v
      rfl
    have hU : (ρ i).val.hom (Dref.generator s) =
        (ρ (D.cuspVertex k.val)).val.hom
          ((pieceReference W₀ D st (D.cuspVertex k.val)).generator (prescribedCuspSlot D k.val)) := by
      change (ρ i).val.hom (Dref.generator (targetBoundaryIndex A hc β D W p a c (Sum.inl k))) = _
      rw [hs']
      exact hOriginal k.val i hk
    have hQIndex := congrArg Q hk
    obtain ⟨b,hb⟩ := hCusps k.val
    let u : Deck Child := ⟨(ρ i).val.hom (Dref.generator s),⟨Dref.generator s,rfl⟩⟩
    let hInc := subgroupPSL_le Δ (cutStabilizer Δ l K w)
    change pslConjugateOrInverse (Subgroup.inclusion hInc (TChild u))
      (l.equivalence (cuspClassPrimitive l.group (β p.1 k.val)).val)
    refine ⟨b * g⁻¹,?_⟩
    rcases hb with hb | hb
    · left
      apply Subtype.ext
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inclusion]
      change _ = ((b : PSL2) * (g : PSL2)⁻¹) *
        (R * (ρ i).val.hom (Dref.generator s) * R⁻¹) * ((b : PSL2) * (g : PSL2)⁻¹)⁻¹
      rw [hb,hU,hQIndex]
      dsimp only [R]
      group
    · right
      apply Subtype.ext
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inclusion]
      change _ = ((b : PSL2) * (g : PSL2)⁻¹) *
        (R * (ρ i).val.hom (Dref.generator s) * R⁻¹)⁻¹ * ((b : PSL2) * (g : PSL2)⁻¹)⁻¹
      rw [hb,hU,hQIndex]
      dsimp only [R]
      group

end WP.V5.Stage1.DisjointCarriers
