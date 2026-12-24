import Papers.WP.Proof.Local.DisjointCarriers.PrescribedParentOriginalChildAtlas
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphTargetSignedWalls
import Papers.WP.Proof.Local.GenuineCutModuli.ActualInputs
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedOriginalWindow
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawCuspIncidence
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphSourceCuspIncidence
import Papers.WP.Proof.Local.DisjointCarriers.MarkedPSLCutIncidence
import Papers.WP.Proof.External.MulticurveCutIsomorphism
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawGenus
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedCutGenusTransport

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
open Set
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.ActualCutFibre
open WP.V5.Local.CoreCover WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (hc : CompleteAmbient A)
  {S : SourceBundle A hc} (W₀ : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ i, Stable (D.genus i) (D.boundaryCount i))

open WP.V5.Local.WordMinimum GraphSeam WP.V5.Stage1.ReferenceCutModel
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Spectral.ConjugateExponentProof
open WP.V5.Local.BasedCarrier
open FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory

/-- The sewn original WP sample lies in the prescribed actual cut fibre,
with the full original descriptor, placed prescribed child cores and
their original arclength sewing phases. -/
theorem exists_original_wp_window_with_prescribed_marked_walls_of_original_children
    (hg : Stable g n)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (root : Fin D.components) (x : PositiveLengths r) (τ : Fin r → ℝ)
    (W : ℝ) (hW : ∀ e, x.val e ≤ W)
    (Y : PieceTuple (G := G) D x.val) :
    ∃ (ρ : ∀ i, PieceRepresentation W₀ D st x.val i)
      (p : ActualPoint A hc β D W)
      (a : (actualDescriptor A hc β D W p).Isomorphism D)
      (Q : Fin D.components → PSL2) (z : Fin D.components → ℍ),
      let B := A.model g n p.1
      let l := chosenSourceLift B.surface
      let _ := source_lift_discrete B.surface l
      let _ := source_lift_free B.surface l
      let κ := nativeTuple B (hc g n p.1) l p.2.val
      let hi := nativeTuple_injective B (hc g n p.1) l p.2.val
      let hs := nativeTuple_simple B (hc g n p.1) l p.2.val
      let hd := nativeTuple_disjoint B (hc g n p.1) l p.2.val
      let hf := source_lift_finite_area B.surface (hc g n p.1) l
      let K := orderedCut l.group κ
      actualLengths A hc β D W p = x ∧
      ∃ hz : ∀ i, z i ∈ FiniteCut.cutOpen l.group K,
        (∀ i, (Slices.typeSource _ _ (st i)).toOriginal (D.boundaryLengths x.val i)
            (cutLengthFace D x i).nonnegative (BorderedWP.toModuli (ρ i)) = Y i ∧
          componentEquiv l.group κ hi hs hd hf (β p.1)
              (factoryVertex l.group K (z i) (hz i)) = a.vertexEquiv.symm i ∧
          pieceDomain l.group K (z i) = (Homeomorph.smul (Q i)) '' coreDomain (ρ i).val.hom.range ∧
          (Deck (BorderedWP.markedImage (ρ i))).map (MulAut.conj (Q i)).toMonoidHom =
            Deck (cutSurface (S.group g n hg p.1) l K (z i))) ∧
        (∀ (e : Fin r) (j : Fin 2), ∃ d : l.group,
          let i := D.edgeVertex (e,j)
          axisLift l.group (κ e) d =
            (Homeomorph.smul (Q i)) '' axisSet (prescribedCuffDeck W₀ D st x ρ e j) ∧
          axisLift l.group (κ e) d ⊆ frontier (pieceDomain l.group K (z i)) ∧
          finTwoEquiv.symm (cutLiftSide l.group (z i) (κ e) d) =
            (if a.flip e then j.rev else j)) ∧
        (∀ j : Fin n,
          let i := D.cuspVertex j
          let u := Q i * (ρ i).val.hom ((pieceReference W₀ D st i).generator (prescribedCuspSlot D j)) *
            (Q i)⁻¹
          let b₀ : PSL2 := (l.equivalence (cuspClassPrimitive l.group (β p.1 j)).val).val
          ∃ d : Deck (S.group g n hg p.1),
            b₀ = (d : PSL2) * u * (d : PSL2)⁻¹ ∨ b₀ = (d : PSL2) * u⁻¹ * (d : PSL2)⁻¹) ∧
        let F := actual_prescribed_graph_frames W₀ D st x ρ τ
        ∀ e : Fin r, ∃ d : Deck (S.group g n hg p.1), ∀ t : ℝ,
          (d : PSL2) • (Q (D.edgeVertex (e,0)) • conjugateAxis (F.frame e 0) t) =
            Q (D.edgeVertex (e,1)) • conjugateAxis (F.frame e 1) (τ e - t) := by
  obtain ⟨ρ,hY⟩ := exists_prescribed_piece_representations A hc W₀ Slices D st x Y
  let F := actual_prescribed_graph_frames W₀ D st x ρ τ
  obtain ⟨q,Γ,cut,C,P,σ,hPaths,hΓ,hDeck,hSimple,hCut,hC,hP,hMark⟩ :=
    actual_prescribed_parent_with_full_original_marking_of_original_children (W₀ := W₀) (ρ := ρ) (τ := τ)
      hg hConn hEuler root
  let M : CofiniteSurfaceGroup := ⟨FN.markedImage σ,σ.property.cofinite⟩
  have hM : Γ = M := Subtype.ext hΓ.symm
  subst Γ
  let Λ := FN.markedImage σ
  let l := surfaceLift Λ
  let _ : DiscreteTopology l.group := lift_discrete (Deck Λ) l
  let _ : IsCancelSMul (Deck Λ) ℍ := native_free_of_torsionFree (Deck Λ) Λ.property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Λ) l
  let κ := prescribedNativeTuple Λ l cut
  let K := orderedCut l.group κ
  obtain ⟨hi,hs,hd⟩ := prescribedNativeTuple_simple_disjoint Λ l cut hSimple
  let hf := original_lift_area_ne_top M l
  let β₀ := peripheralCuspClassEquiv Λ l P
  let D₀ := cutData l.group κ hi hs hd hf β₀
  let A₀ := componentEquiv l.group κ hi hs hd hf β₀
  have hAxes := F.downstairsCut_eq_projectedSideAxes q Λ cut
    (fun e => (hCut e).2.1) (fun e => (hCut e).2.2)
  let E₀ : Fin D.components ≃ Fin D₀.components :=
    F.prescribedRawCutVertexEquiv_of_original_children Λ l cut q hSimple hDeck hPaths hAxes root
      C (fun i => (hC i).1) hi hs hd hf β₀
  choose w hw using fun i : Fin D.components => componentRegion_nonempty Λ cut (C i)
  have hw0 (i : Fin D.components) : w i ∈ FiniteCut.cutOpen l.group K :=
    (prescribedNativeTuple_cutOpen Λ l cut).symm ▸ (hw i).1
  have hE₀ (i : Fin D.components) : E₀ i = A₀ (factoryVertex l.group K (w i) (hw0 i)) :=
    F.prescribedRawCutVertexEquiv_factoryVertex_of_original_children Λ l cut q hSimple hDeck hPaths hAxes root
      C (fun i => (hC i).1) hi hs hd hf β₀ i (hw i) (hw0 i)
  obtain ⟨flip₀,hEdge₀⟩ := F.prescribedRawCut_edge_eq_of_original_children Λ l cut q hSimple hDeck hPaths
    (fun e => (hCut e).2.1) hAxes root C (fun i => (hC i).1) hi hs hd hf β₀
  have hp (e : Fin r) : (cut e).period ≤ W := (hCut e).1 ▸ hW e
  obtain ⟨v,T,hT,hL,hTrace,hOpen,hPieces,hCusps⟩ :=
    actual_marked_sewn_psl_window_transport A hc W₀ hg β hLabels σ l cut hSimple W hp
  let X := (W₀.typeData g n hg).moduli (toUnmarkedClass σ)
  let B := A.model g n X
  let m := chosenSourceLift B.surface
  let _ : DiscreteTopology m.group := source_lift_discrete B.surface m
  let _ : IsCancelSMul m.group ℍ := source_lift_free B.surface m
  let Δ := S.group g n hg X
  let ξ := nativeTuple B (hc g n X) m v
  let J := orderedCut m.group ξ
  let hξi := nativeTuple_injective B (hc g n X) m v
  let hξs := nativeTuple_simple B (hc g n X) m v
  let hξd := nativeTuple_disjoint B (hc g n X) m v
  let hξf := source_lift_finite_area B.surface (hc g n X) m
  let D₁ := descriptor B (hc g n X) m (β X) v
  let A₁ := componentEquiv m.group ξ hξi hξs hξd hξf (β X)
  have hOpen' : (fun y : ℍ => T • y) '' FiniteCut.cutOpen l.group K = FiniteCut.cutOpen m.group J := by
    rw [prescribedNativeTuple_cutOpen]
    exact hOpen
  let EE := actualPSLCutComponentEquiv Λ Δ l m T hT K J hOpen'
  let E₁ := A₀.symm.trans (EE.trans A₁)
  let E : Fin D.components ≃ Fin D₁.components := E₀.trans E₁
  have hw1 (i : Fin D.components) : T • w i ∈ FiniteCut.cutOpen m.group J :=
    hOpen'.subset ⟨w i, hw0 i, rfl⟩
  have hEE (i : Fin D.components) : EE (factoryVertex l.group K (w i) (hw0 i)) =
      factoryVertex m.group J (T • w i) (hw1 i) :=
    actualPSLCutComponentEquiv_factoryVertex Λ Δ l m T hT K J hOpen' (w i) (hw0 i)
  have hE (i : Fin D.components) : E i = A₁ (factoryVertex m.group J (T • w i) (hw1 i)) := by
    change A₁ (EE (A₀.symm (E₀ i))) = _
    rw [hE₀ i,A₀.symm_apply_apply,hEE i]
  obtain ⟨flip,hWalls⟩ := F.target_signed_half_walls q Λ Δ l m cut hDeck hPaths
    (fun e => (hCut e).2.1) C (fun i => (hC i).1) ξ hξi hξs hξd T hT hTrace hOpen w hw
  have hEdge (e : Fin r) (j : Fin 2) :
      E (D.edgeVertex (e,j)) = D₁.edgeVertex (e,if flip e then j.rev else j) := by
    let i := D.edgeVertex (e,j)
    rw [hE i]
    obtain ⟨d,hAxis,hFront,hSign,hV⟩ := hWalls e j
    exact congrArg A₁ hV.symm
  have hCusp (j : Fin n) : E (D.cuspVertex j) = D₁.cuspVertex j := by
    let i := D.cuspVertex j
    change E i = A₁ (GlobalFactory.cuspVertex m.group J (β X j))
    rw [hE i]
    congr 1
    have hMem : (P.generator j : PSL2) ∈ Deck (componentSurface Λ cut (C i)) := by
      rw [(hC i).2.2,hP j]
      exact F.placedCuspDeck_mem q j
    have hTMem : T * (P.generator j : PSL2) * T⁻¹ ∈
        Deck (cutSurface Δ m J (T • w i)) := by
      rw [← (hPieces (C i) (w i) (hw i)).2]
      exact Subgroup.mem_map.mpr ⟨_,hMem,rfl⟩
    exact (original_wp_source_cuspVertex_of_marking Λ Δ m T hT J _ (hw1 i)
      (β X j) (P.generator j) (σ.val.hom ((W₀.typeData g n hg).referencePeripheral.generator j))
      (hMark j) (hCusps j) hTMem).symm
  have hCusp₀ (j : Fin n) : E₀ (D.cuspVertex j) = D₀.cuspVertex j :=
    F.prescribedRawCut_cusp_eq_of_original_children q Λ l cut hSimple hDeck hPaths hAxes root
      C (fun i => (hC i).1) hi hs hd hf P hP β₀ (fun _ => rfl) j
  have hRawGenus := F.prescribedRawCut_genus_eq_of_incidence_of_original_children Λ l cut q hSimple hDeck hPaths hAxes
    root C (fun i => (hC i).1) hi hs hd hf β₀ flip₀ hCusp₀ hEdge₀
  let hKₛ := orderedCut_simple l.group κ hs
  let hK𝒟 := orderedCut_disjoint l.group κ hd
  let hJₛ := orderedCut_simple m.group ξ hξs
  let hJ𝒟 := orderedCut_disjoint m.group ξ hξd
  have hTargetGenus (i : Fin D.components) : D₁.genus (E i) = D.genus i := by
    let v₀ := factoryVertex l.group K (w i) (hw0 i)
    let v₁ := factoryVertex m.group J (T • w i) (hw1 i)
    let B₀ := bordered l.group K hf hKₛ hK𝒟 v₀
    let B₁ := bordered m.group J hξf hJₛ hJ𝒟 v₁
    have hv₀ : A₀.symm (E₀ i) = v₀ := by rw [hE₀ i,A₀.symm_apply_apply]
    have hv₁ : A₁.symm (E i) = v₁ := by rw [hE i,A₁.symm_apply_apply]
    have hb₀ := boundaryCount_eq_model l.group κ hi hs hd hf β₀ (E₀ i)
    change D₀.boundaryCount (E₀ i) =
      (bordered l.group K hf hKₛ hK𝒟 (A₀.symm (E₀ i))).cusps +
        (bordered l.group K hf hKₛ hK𝒟 (A₀.symm (E₀ i))).boundaries at hb₀
    rw [hv₀] at hb₀
    have hb₁ := boundaryCount_eq_model m.group ξ hξi hξs hξd hξf (β X) (E i)
    change D₁.boundaryCount (E i) =
      (bordered m.group J hξf hJₛ hJ𝒟 (A₁.symm (E i))).cusps +
        (bordered m.group J hξf hJₛ hJ𝒟 (A₁.symm (E i))).boundaries at hb₁
    rw [hv₁] at hb₁
    have hCounts : B₀.cusps + B₀.boundaries = B₁.cusps + B₁.boundaries := by
      clear hv₀ hv₁
      change (bordered l.group K hf hKₛ hK𝒟 v₀).cusps +
        (bordered l.group K hf hKₛ hK𝒟 v₀).boundaries =
        (bordered m.group J hξf hJₛ hJ𝒟 v₁).cusps +
        (bordered m.group J hξf hJₛ hJ𝒟 v₁).boundaries
      rw [← hb₀,← hb₁]
      exact (boundaryCount_eq_of_original_incidence D D₀ E₀ flip₀ hCusp₀ hEdge₀ i).symm.trans
        (boundaryCount_eq_of_original_incidence D D₁ E _ hCusp hEdge i)
    have hGen := original_lifted_raw_factory_genus_eq Λ Δ l m T hT K J hOpen'
      hf hξf hKₛ hK𝒟 hJₛ hJ𝒟 (w i) (hw0 i) hCounts
    change (bordered m.group J hξf hJₛ hJ𝒟 (A₁.symm (E i))).genus = D.genus i
    rw [hv₁]
    refine hGen.trans ?_
    have hG := hRawGenus i
    change (bordered l.group K hf hKₛ hK𝒟 (A₀.symm (E₀ i))).genus = D.genus i at hG
    rw [hv₀] at hG
    exact hG
  let a₀ : D.Isomorphism D₁ := ⟨E,flip,hTargetGenus,hCusp,hEdge⟩
  let p : ActualPoint A hc β D W := ⟨X,v,⟨a₀.symm⟩⟩
  let a : (actualDescriptor A hc β D W p).Isomorphism D := a₀.symm
  refine ⟨ρ,p,a,(fun i => T * q i),(fun i => T • w i),
    Subtype.ext (funext (fun e => (hL e).trans (hCut e).1)),hw1,?_,?_,?_,?_⟩
  · intro i
    have hPiece := hPieces (C i) (w i) (hw i)
    refine ⟨hY i,(hE i).symm,?_,?_⟩
    · rw [← hPiece.1,(hC i).2.1,PrescribedGraphFrames.placedClosedCore,image_image]
      exact image_congr (fun y _ => (mul_smul T (q i) y).symm)
    · have he : (MulAut.conj T).toMonoidHom.comp (MulAut.conj (q i)).toMonoidHom =
          (MulAut.conj (T * q i)).toMonoidHom := by
        ext b
        change T * (q i * b * (q i)⁻¹) * T⁻¹ = (T*q i) * b * (T*q i)⁻¹
        group
      have hGp := hPiece.2
      rw [(hC i).2.2] at hGp
      change (((Deck (BorderedWP.markedImage (ρ i))).map (MulAut.conj (q i)).toMonoidHom).map
          (MulAut.conj T).toMonoidHom) = _ at hGp
      simpa only [Subgroup.map_map,he] using hGp
  · intro e j
    obtain ⟨d,hAxis,hFront,hSign,hV⟩ := hWalls e j
    refine ⟨d,?_,hFront,hSign⟩
    rw [hAxis,PrescribedGraphFrames.placedAxis,← F.axis_exact e j,image_image]
    exact image_congr (fun y _ => (mul_smul T (q (D.edgeVertex (e,j))) y).symm)
  · intro j
    let i := D.cuspVertex j
    obtain ⟨d,hMatch⟩ := original_wp_source_peripheral_conjugacy Λ Δ T hT (P.generator j)
      (m.equivalence (cuspClassPrimitive m.group (β X j)).val)
      (σ.val.hom ((W₀.typeData g n hg).referencePeripheral.generator j)) (hMark j) (hCusps j)
    have hDeck' :
        (conjugateDeckEquiv Λ Δ T hT (P.generator j) : PSL2) =
          (T * q i) * (ρ i).val.hom ((pieceReference W₀ D st i).generator (prescribedCuspSlot D j)) *
            (T * q i)⁻¹ := by
      rw [conjugateDeckEquiv_coe,hP j,PrescribedGraphFrames.placedCuspDeck]
      change T * (q i * (ρ i).val.hom
        ((pieceReference W₀ D st i).generator (prescribedCuspSlot D j)) * (q i)⁻¹) * T⁻¹ = _
      group
    refine ⟨d,?_⟩
    rcases hMatch with h | h
    · left
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,hDeck'] using congrArg Subtype.val h
    · right
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,hDeck'] using congrArg Subtype.val h

  · intro _frames e
    let d := F.forwardParentDeck q Λ hDeck e
    refine ⟨conjugateDeckEquiv Λ Δ T hT d,?_⟩
    intro t
    rw [conjugateDeckEquiv_coe]
    change (T * F.forward q e * T⁻¹) •
        ((T * q (D.edgeVertex (e,0))) • conjugateAxis (F.frame e 0) t) =
      (T * q (D.edgeVertex (e,1))) • conjugateAxis (F.frame e 1) (τ e - t)
    simp only [PrescribedGraphFrames.forward,mul_smul,inv_smul_smul,F.twist]

end WP.V5.Stage1.DisjointCarriers
