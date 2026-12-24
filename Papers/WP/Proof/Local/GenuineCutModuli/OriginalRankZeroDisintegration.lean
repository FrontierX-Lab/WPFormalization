import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRankZeroLabelDictionary
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalZeroMeasuredLabelledModuli
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPlacedChildIdentification
import Papers.WP.Proof.Local.GenuineCutModuli.PointwiseDecoderInvariance
import Papers.WP.Proof.Local.GenuineCutModuli.PieceWPKernel

/-! The true empty cut is the same complete WP source with the actual
fixed child cusp reindexing. Its exact disintegration follows with a
unit edge-length and orientation factor. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CosetUnfolding
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift
open WP.V5.ActualCutFibre WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {g n : ℕ} (hg : WP.Stable g n) (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

local instance rankZeroLiftDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group :=
  source_lift_discrete (A.model g n X).surface _
local instance rankZeroLiftFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ :=
  source_lift_free (A.model g n X).surface _

private theorem original_empty_child_deck_eq (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (z : ℍ) :
    Deck (cutSurface Γ l ∅ z) = Deck Γ := by
  unfold cutSurface
  rw [cutStabilizer_empty_eq_top]
  apply le_antisymm (subgroupPSL_le Γ ⊤)
  intro d hd
  exact Subgroup.mem_map.mpr ⟨⟨d,hd⟩,by simp,rfl⟩

/-- The exact frozen genuine-child disintegration in the empty-cut case. -/
theorem classical_genuine_child_disintegration_rank_zero
    (D : MulticurveCutData n 0) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) :
    ClassicalGenuineChildDisintegrationTarget A hc β D W W₀ J st hg := by
  classical
  intro hLabels _ _ hConn hEuler F hF
  have hD := eq_emptyCutDescriptor D hConn hEuler
  subst D
  let D := emptyCutDescriptor g n
  let _ : Unique (Fin D.components) := by
    change Unique (Fin 1)
    infer_instance
  let x₀ := emptyPhysicalLengths
  let μ := G.wpMeasure g n (fun _ => 0)
  let σ (c : Fin D.components) : Fin (D.boundaryCount c) ≃ Fin n :=
    (Fintype.equivFin (D.Boundary c)).symm.trans (emptyCutCuspBoundaryEquiv g n c).symm
  have hCusp (c : Fin D.components) (j : {j : Fin n // D.cuspVertex j = c}) :
      σ c ((Fintype.equivFin (D.Boundary c)) (Sum.inl j)) = j.val := by
    change (emptyCutCuspBoundaryEquiv g n c).symm
      ((Fintype.equivFin (D.Boundary c)).symm ((Fintype.equivFin (D.Boundary c)) (Sum.inl j))) = j.val
    rw [Equiv.symm_apply_apply]
    rfl
  choose e hMeasure hGeom using fun c : Fin D.components =>
    exists_original_zero_measured_labelled_moduli_equiv W₀ J hg β hLabels
      (show D.genus c = g from rfl) (emptyCutDescriptor_boundaryCount g n c) (st c)
      (D.boundaryLengths x₀.val c) (emptyCutDescriptor_boundaryLengths g n c x₀.val) (σ c)
  let Y (X : G.Moduli g n (fun _ => 0)) : PieceTuple (G := G) D x₀.val := fun c => e c X
  let ν (c : Fin D.components) := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x₀.val c)
  let _ (c : Fin D.components) : IsFiniteMeasure (ν c) :=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st c) (cutLengthFace D x₀ c).nonnegative)⟩
  let _ : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ hg (fun _ => le_rfl))⟩
  have hY : MeasurePreserving Y μ (pieceWP (G := G) D x₀.val) := by
    have hProd := measurePreserving_pi (fun _ : Fin D.components => μ) ν hMeasure
    exact hProd.comp ((measurePreserving_funUnique μ (Fin D.components)).symm
      (MeasurableEquiv.funUnique (Fin D.components) (G.Moduli g n (fun _ => 0))))
  intro ψ hψ hInv
  have hYAt (X : G.Moduli g n (fun _ => 0)) :
      let p := emptyOriginalActualPoint A hc D W β rfl X
      ψ (decode A hc β D W W₀ J st F p) = ψ ⟨x₀,Y X⟩ := by
    intro p
    let E := actualDescriptor A hc β D W p
    have hE : E = D := empty_original_descriptor_eq A hc W β X
    let I : D.Isomorphism E := hE.symm ▸ MulticurveCutData.Isomorphism.refl D
    let x := actualLengths A hc β D W p
    have hx : x = x₀ := Subtype.ext (funext fun i => i.elim0)
    let Yx : PieceTuple (G := G) D x.val := hx.symm ▸ Y X
    let B := A.model g n X
    let hComp := hc g n X
    let hReg := SB.regularity g n hg X
    let l := chosenSourceLift B.surface
    let κ := nativeTuple B hComp l p.2.val
    let hi := nativeTuple_injective B hComp l p.2.val
    let hs := nativeTuple_simple B hComp l p.2.val
    let hd := nativeTuple_disjoint B hComp l p.2.val
    let R := SB.group g n hg X
    let C := orderedCut l.group κ
    let Γ (c : Fin E.components) := componentGroup B hComp hReg l κ hi hs hd (β X) c
    let z (c : Fin E.components) := componentPoint B hComp l κ hi hs hd (β X) c
    let incl (c : Fin E.components) := subgroupPSL_le R (cutStabilizer R l C (z c))
    have hDeck (c : Fin E.components) : Deck (Γ c) = Deck R := by
      change Deck (cutSurface R l C (z c)) = Deck R
      rw [show C = ∅ from orderedCut_rank_zero κ]
      exact original_empty_child_deck_eq R l (z c)
    have hMarked (t : PositiveLengths 0) (ht : t = x₀) (c : Fin D.components) :
        let Yt : PieceTuple (G := G) D t.val := ht.symm ▸ Y X
        ∃ (ρ : PieceRepresentation W₀ D st t.val c) (q : PSL2),
          (J.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D t c).nonnegative
            (BorderedWP.toModuli ρ) = Yt c ∧
          (BorderedWP.markedImage ρ).val.group.map (MulAut.conj q).toMonoidHom = Deck (Γ (I.vertexEquiv c)) ∧
          ∀ j : {j : Fin n // D.cuspVertex j = c}, ∃ w : Deck R,
            (w : PSL2) = q * ρ.val.hom ((pieceReference W₀ D st c).generator
              ((Fintype.equivFin (D.Boundary c)) (Sum.inl j))) * q⁻¹ ∧
            pslConjugateOrInverse w (l.equivalence (cuspClassPrimitive l.group (β X j.val)).val) := by
      intro Yt
      subst t
      obtain ⟨ρ,q,hρ,hQ,hWord⟩ := hGeom c X
      refine ⟨ρ,q,hρ,hQ.trans (hDeck _).symm,fun j => ?_⟩
      have h := hWord ((Fintype.equivFin (D.Boundary c)) (Sum.inl j))
      rw [hCusp] at h
      exact h
    choose ρ q hRead hQ hWord using fun c : Fin D.components => hMarked x hx c
    have hPiece : ∃ a : E.Isomorphism D, ∀ c,
        ReindexedPieceIdentification A hc β D W W₀ J st p a c (Yx (a.vertexEquiv c)) := by
      apply actual_child_identification_of_placed_marked_readout A hc W₀ J D W β st hg p I Yx ρ q hQ hRead
      · intro c s
        exact s.val.1.elim0
      · intro c j
        obtain ⟨w,hw,hC⟩ := hWord c j
        let b := (pieceReference W₀ D st c).generator ((Fintype.equivFin (D.Boundary c)) (Sum.inl j))
        have hEq : Subgroup.inclusion (incl (I.vertexEquiv c))
            (placedMarkedDeckEquiv (ρ c) (Γ (I.vertexEquiv c)) (q c) (hQ c) b) = w := by
          apply Subtype.ext
          exact (placedMarkedDeckEquiv_coe (ρ c) (Γ (I.vertexEquiv c)) (q c) (hQ c) b).trans hw.symm
        rw [←hEq] at hC
        exact hC
    have hRel := physicalRelabel_of_identified_piece_points A hc W₀ J hg D W β st p (F p) Yx (hF p) hPiece
    have hCastAux (a b : PositiveLengths 0) (h : a = b) (v : PieceTuple (G := G) D b.val) :
        (⟨a,h.symm ▸ v⟩ : CutModuli (W0 := W₀) (D := D) J st) = ⟨b,v⟩ := by
      cases h
      rfl
    have hCast : (⟨x,Yx⟩ : CutModuli (W0 := W₀) (D := D) J st) = ⟨x₀,Y X⟩ :=
      hCastAux x x₀ hx (Y X)
    exact (hInv (decode A hc β D W W₀ J st F p) ⟨x,Yx⟩ hRel).trans (congrArg ψ hCast)
  have hTest : Measurable (fun Y₀ : PieceTuple (G := G) D x₀.val => ψ ⟨x₀,Y₀⟩) := by
    apply hψ.comp
    apply measurable_comap_iff.mpr
    change Measurable (fun Y₀ : PieceTuple (G := G) D x₀.val => (x₀.val,
      fun c => moduliSlice (pieceReference W₀ D st c) (cutLengthFace D x₀ c)
        (((J.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x₀ c).nonnegative).symm (Y₀ c))))
    refine measurable_const.prodMk (measurable_pi_iff.mpr fun c => ?_)
    exact (measurable_moduliSlice _ _).comp
      (((J.typeSource _ _ (st c)).toOriginal _ _).symm.measurable.comp (measurable_pi_apply c))
  have hShape : trueShapeSum A hc β D W W₀ J st F ψ = fun X => ψ ⟨x₀,Y X⟩ := by
    funext X
    exact (trueShapeSum_rank_zero_eq_empty_original_point A hc D W β W₀ J st rfl F ψ X).trans (hYAt X)
  refine ⟨hShape.symm ▸ hTest.comp hY.measurable,measurable_pieceWP_lintegral W₀ J D st ψ hψ,?_⟩
  rw [hShape,hY.lintegral_comp hTest,orientationStabilizerIndex_rank_zero,
    Nat.cast_one,inv_one,one_mul,positiveLengthMeasure_rank_zero]
  have hWindow : {x : PositiveLengths 0 | ∀ i,x.val i ≤ W} = univ := by ext x; simp
  rw [hWindow,Measure.restrict_univ]
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  exact (lintegral_dirac' _ (measurable_pieceWP_lintegral W₀ J D st ψ hψ)).symm

end WP.V5.GenuineChildCut
