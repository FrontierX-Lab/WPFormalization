import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawIncidence
import Papers.WP.Proof.Local.DisjointCarriers.MarkedCutPlaneTransport
import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.DeckBands

/-! The actual WP frame carries each prescribed half-wall to a full
lift of its original ordered target curve. The same flip determines the
two formal side labels and the actual target component incidences. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.WPSource WP.V5.GenuineChildCut GraphSeam
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ReferenceCutModel
open WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}
  (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ Δ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (m : SL2Lift (Deck Δ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]

/-- A single ordered flip is witnessed by whole transformed lifted walls
at the specified actual points, including when the two vertices of a
seam are the same. -/
theorem target_signed_half_walls (cut : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ a' : Word (F.nativeAlgebra q) a b, a'.eval = 1)
    (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e,1))
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (ξ : Fin r → Classes.Primitive m.group) (hi : Function.Injective ξ)
    (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection m.group ∘
      (Classes.representative m.group (ξ e)).axis) (Ico 0 (Classes.length m.group (ξ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace m.group (ξ i)) (Classes.trace m.group (ξ j)))
    (T : PSL2) (hT : (Deck Γ).map (MulAut.conj T).toMonoidHom = Deck Δ)
    (hTrace : ∀ e, Classes.trace m.group (ξ e) =
      completeLiftedConjugacy Γ Δ l m T hT '' Classes.trace l.group (prescribedNativeTuple Γ l cut e))
    (hOpen : (fun z : ℍ => T • z) '' CutTree.cutOpen Γ cut =
      FiniteCut.cutOpen m.group (orderedCut m.group ξ))
    (w : Fin D.components → ℍ) (hw : ∀ i, w i ∈ componentRegion Γ cut (C i)) :
    let K := orderedCut m.group ξ
    ∃ flip : Fin r → Bool, ∀ (e : Fin r) (j : Fin 2),
      let z := T • w (D.edgeVertex (e,j))
      let k := if flip e then j.rev else j
      ∃ b : m.group,
        axisLift m.group (ξ e) b = (fun p : ℍ => T • p) '' F.placedAxis q (e,j) ∧
        axisLift m.group (ξ e) b ⊆ frontier (pieceDomain m.group K z) ∧
        finTwoEquiv.symm (cutLiftSide m.group z (ξ e) b) = k ∧
        sideVertex m.group ξ hi hs hd (e,k) =
          factoryVertex m.group K z (hOpen.subset ⟨w (D.edgeVertex (e,j)),(hw _).1,rfl⟩) := by
  intro K
  let κ := prescribedNativeTuple Γ l cut
  let K₀ := orderedCut l.group κ
  let E := completeLiftedDeckEquiv Γ Δ l m T hT
  let f : ℍ ≃ᵢ ℍ := ⟨(Homeomorph.smul T).toEquiv,isometry_smul ℍ T⟩
  let Q := completeLiftedConjugacy Γ Δ l m T hT
  have hE (a : l.group) (z : ℍ) : E a • f z = f (a • z) := by
    have h : (m.equivalence (E a) : PSL2) = T * (l.equivalence a : PSL2) * T⁻¹ := by
      dsimp only [E,completeLiftedDeckEquiv,MulEquiv.trans_apply]
      rw [m.equivalence.apply_symm_apply,conjugateDeckEquiv_coe]
    change ((E a : m.group) : SL(2,ℝ)) • (T • z) = T • ((a : SL(2,ℝ)) • z)
    rw [← lift_action (Deck Δ) m (E a),← lift_action (Deck Γ) l a,h,mul_smul,mul_smul,inv_smul_smul]
  have hQ (z : ℍ) : Q (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection m.group (f z) :=
    completeLiftedConjugacy_projection Γ Δ l m T hT z
  have hRawOpen : f '' FiniteCut.cutOpen l.group K₀ = FiniteCut.cutOpen m.group K := by
    change (fun z : ℍ => T • z) '' FiniteCut.cutOpen l.group K₀ = _
    rw [prescribedNativeTuple_cutOpen]
    exact hOpen
  have hzRaw {c : Vertex Γ cut} {z : ℍ} (hz : z ∈ componentRegion Γ cut c) :
      z ∈ FiniteCut.cutOpen l.group K₀ := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
  have hzTarget {c : Vertex Γ cut} {z : ℍ} (hz : z ∈ componentRegion Γ cut c) :
      T • z ∈ FiniteCut.cutOpen m.group K := hOpen.subset ⟨z,hz.1,rfl⟩
  have hRegion (c : Vertex Γ cut) {z : ℍ} (hz : z ∈ componentRegion Γ cut c) :
      cutComponent m.group K (T • z) = (fun p : ℍ => T • p) '' componentRegion Γ cut c := by
    rw [← prescribedNativeTuple_chamber_eq Γ l cut c hz]
    exact (image_cutComponent l.group m.group f K₀ K hRawOpen z (hzRaw hz)).symm
  have hFront (c : Vertex Γ cut) {z : ℍ} (hz : z ∈ componentRegion Γ cut c) :
      frontier (pieceDomain m.group K (T • z)) =
        (fun p : ℍ => T • p) '' frontier (componentRegion Γ cut c) := by
    have hF : frontier (pieceDomain m.group K (T • z)) = frontier (cutComponent m.group K (T • z)) := by
      let U := cutComponent m.group K (T • z)
      have hiU : interior (closure U) = U :=
        pieceDomain_interior_eq_component m.group K (T • z) (hzTarget hz)
      have ho : IsOpen U := cutComponent_open m.group K (T • z)
      change closure (closure U) \ interior (closure U) = closure U \ interior U
      rw [closure_closure,hiU,ho.interior_eq]
    rw [hF,hRegion c hz]
    exact ((Homeomorph.smul T).image_frontier (componentRegion Γ cut c)).symm
  let Z (e : Fin r) (j : Fin 2) := T • w (D.edgeVertex (e,j))
  let bType (e : Fin r) (j : Fin 2) (b : m.group) :=
    axisLift m.group (ξ e) b = (fun p : ℍ => T • p) '' F.placedAxis q (e,j) ∧
    axisLift m.group (ξ e) b ⊆ frontier (pieceDomain m.group K (Z e j))
  let side (e : Fin r) (j : Fin 2) (b : m.group) :=
    finTwoEquiv.symm (cutLiftSide m.group (Z e j) (ξ e) b)
  have hPair (e : Fin r) : ∃ b₀ b₁ : m.group,
      bType e 0 b₀ ∧ bType e 1 b₁ ∧ side e 0 b₀ ≠ side e 1 b₁ := by
    let i₀ := D.edgeVertex (e,0)
    let i₁ := D.edgeVertex (e,1)
    let g := F.forwardParentDeck q Γ hDeck e
    let bF := E (l.equivalence.symm g)
    let c₀ := componentAction Γ cut g (C i₀)
    let c₁ := C i₁
    have hMove (z : ℍ) : bF • (T • z) = T • ((g : PSL2) • z) := by
      change bF • f z = f ((g : PSL2) • z)
      rw [show (g : PSL2) • z = (l.equivalence.symm g) • z from by
        change (g : PSL2) • z = ((l.equivalence.symm g : l.group) : SL(2,ℝ)) • z
        rw [← lift_action (Deck Γ) l (l.equivalence.symm g),l.equivalence.apply_symm_apply]]
      exact hE (l.equivalence.symm g) z
    have hMid : (g : PSL2) • w i₀ ∈ componentRegion Γ cut c₀ := by
      rw [componentRegion_move]
      exact ⟨w i₀,hw i₀,rfl⟩
    obtain ⟨hne,hFr₀,_,_⟩ :=
      F.forward_cut_chambers_adjacent q Γ cut hDeck hConnect hAxis C hCh e
    obtain ⟨d,hdAxis⟩ := prescribedNativeTuple_lift_range Γ l cut e
    obtain ⟨b₁,hb₁⟩ := image_ordered_axisLift l.group m.group E f hE Q hQ κ ξ hTrace e d
    have hL₁ : axisLift m.group (ξ e) b₁ = (fun p : ℍ => T • p) '' F.placedAxis q (e,1) := by
      rw [← hb₁,hdAxis,hAxis e]
      rfl
    have hWallCommon : axisLift m.group (ξ e) b₁ ⊆
        frontier (pieceDomain m.group K (T • ((g : PSL2) • w i₀))) := by
      rw [hL₁,← hAxis e,hFront c₀ hMid]
      exact image_mono hFr₀
    have hSew : (fun z : ℍ => bF • z) '' ((fun z : ℍ => T • z) '' F.placedAxis q (e,0)) =
        (fun z : ℍ => T • z) '' F.placedAxis q (e,1) := by
      calc
        _ = (fun z : ℍ => T • z) '' ((Homeomorph.smul (F.forward q e)) '' F.placedAxis q (e,0)) := by
          rw [image_image,image_image]
          exact image_congr fun z _ => hMove z
        _ = _ := by rw [F.forward_image_placedAxis q e]
    let b₀ := bF⁻¹ * b₁
    have hL₀ : axisLift m.group (ξ e) b₀ = (fun p : ℍ => T • p) '' F.placedAxis q (e,0) := by
      rw [← axisLift_translate m.group (ξ e) b₁ bF⁻¹,hL₁,← hSew,image_image]
      simp only [inv_smul_smul,image_id']
    have hWall (j : Fin 2) :
        ((fun z : ℍ => T • z) '' F.placedAxis q (e,j)) ⊆
          frontier (pieceDomain m.group K (Z e j)) := by
      change _ ⊆ frontier (pieceDomain m.group K (T • w (D.edgeVertex (e,j))))
      rw [hFront (C (D.edgeVertex (e,j))) (hw (D.edgeVertex (e,j)))]
      exact image_mono (F.placedAxis_subset_chamber_frontiers q Γ cut C hCh (e,j)).1
    have hDom₀ := hL₀ ▸ hWall 0
    have hDom₁ := hL₁ ▸ hWall 1
    have hSign : side e 0 b₀ ≠ side e 1 b₁ := by
      intro h
      have hSame := finTwoEquiv.symm.injective h
      have hTranslated :
          cutLiftSide m.group (T • ((g : PSL2) • w i₀)) (ξ e) b₁ =
            cutLiftSide m.group (Z e 1) (ξ e) b₁ := by
        have he := cutLiftSide_translate m.group (Z e 0) (ξ e) b₀ bF
        have hmul : bF * b₀ = b₁ := by dsimp only [b₀]; group
        change cutLiftSide m.group (bF • (T • w i₀)) (ξ e) (bF * b₀) =
          cutLiftSide m.group (Z e 0) (ξ e) b₀ at he
        rw [hMove,hmul] at he
        exact he.trans hSame
      have hEq := cutComponent_eq_of_common_signed_lift m.group K
        (orderedCut_simple m.group ξ hs) (orderedCut_disjoint m.group ξ hd)
        (T • ((g : PSL2) • w i₀)) (Z e 1) (hzTarget hMid) (hzTarget (hw i₁)) (ξ e)
        (orderedCutEquiv m.group ξ hi e).property b₁ hWallCommon hDom₁ hTranslated
      have hSameRegions : (fun z : ℍ => T • z) '' componentRegion Γ cut c₀ =
          (fun z : ℍ => T • z) '' componentRegion Γ cut c₁ :=
        (hRegion c₀ hMid).symm.trans (hEq.trans (hRegion c₁ (hw i₁)))
      exact hne (componentRegion_injective Γ cut
        (Set.image_injective.mpr (MulAction.injective T) hSameRegions))
    exact ⟨b₀,b₁,⟨hL₀,hDom₀⟩,⟨hL₁,hDom₁⟩,hSign⟩
  choose b₀ b₁ h₀ h₁ hne using hPair
  refine ⟨fun e => decide (side e 0 (b₀ e) = 1),?_⟩
  intro e j
  have hOpposed :
      (side e 0 (b₀ e) = 0 ∧ side e 1 (b₁ e) = 1) ∨
      (side e 0 (b₀ e) = 1 ∧ side e 1 (b₁ e) = 0) := by
    have hne' := hne e
    omega
  have hSide (j : Fin 2) (b : m.group) (hb : bType e j b)
      (hSign : side e j b = (if decide (side e 0 (b₀ e) = 1) then j.rev else j)) :
      let z := Z e j
      let k := if decide (side e 0 (b₀ e) = 1) then j.rev else j
      ∃ d : m.group,
        axisLift m.group (ξ e) d = (fun p : ℍ => T • p) '' F.placedAxis q (e,j) ∧
        axisLift m.group (ξ e) d ⊆ frontier (pieceDomain m.group K z) ∧
        side e j d = k ∧ sideVertex m.group ξ hi hs hd (e,k) =
          factoryVertex m.group K z (hzTarget (hw (D.edgeVertex (e,j)))) := by
    refine ⟨b,hb.1,hb.2,hSign,?_⟩
    have hc := original_sideVertex_of_lift m.group ξ hi hs hd e b (Z e j)
      (hzTarget (hw (D.edgeVertex (e,j)))) hb.2
    change sideVertex m.group ξ hi hs hd (e,side e j b) = _ at hc
    rwa [hSign] at hc
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hOpposed with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hj with rfl | rfl
  · exact hSide 0 (b₀ e) (h₀ e) (by simp [ha])
  · exact hSide 1 (b₁ e) (h₁ e) (by simp [ha,hb])
  · exact hSide 0 (b₀ e) (h₀ e) (by simp [ha,show (0 : Fin 2).rev = 1 by decide])
  · exact hSide 1 (b₁ e) (h₁ e) (by simp [ha,hb,show (1 : Fin 2).rev = 0 by decide])

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
