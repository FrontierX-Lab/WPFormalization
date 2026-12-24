import Papers.WP.Proof.Local.DisjointCarriers.PrescribedParentInOriginalMarking
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedPSLWindowTransport

/-! Arbitrary prescribed original WP child points are realized on one
original parent window with their actual core and deck coordinates. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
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

/-- All prescribed original children lie in one actual marked WP
surface window. The original intrinsic closed cuts and their effective
deck groups are the conjugated specified cores, with exactly the
original prescribed positive lengths. -/
theorem exists_original_wp_window_with_prescribed_children
    (hg : Stable g n)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (root : Fin D.components) (x : PositiveLengths r) (τ : Fin r → ℝ)
    (W : ℝ) (hW : ∀ e, x.val e ≤ W)
    (Y : PieceTuple (G := G) D x.val) :
    ∃ (ρ : ∀ i, PieceRepresentation W₀ D st x.val i)
      (X : G.Moduli g n (fun _ => 0)) (σ : Window (A.model g n X) r W)
      (Q : Fin D.components → PSL2) (z : Fin D.components → ℍ),
      let B := A.model g n X
      let l := chosenSourceLift B.surface
      let _ := source_lift_discrete B.surface l
      let _ := source_lift_free B.surface l
      let K := FiniteCut.MarkedCut.orderedCut l.group (nativeTuple B (hc g n X) l σ)
      (∀ e, B.curves.length (σ.val e) = x.val e) ∧
      ∀ i,
        (Slices.typeSource _ _ (st i)).toOriginal (D.boundaryLengths x.val i)
          (cutLengthFace D x i).nonnegative (BorderedWP.toModuli (ρ i)) = Y i ∧
        z i ∈ FiniteCut.cutOpen l.group K ∧
        FiniteCut.pieceDomain l.group K (z i) =
          (Homeomorph.smul (Q i)) '' coreDomain (ρ i).val.hom.range ∧
        (Deck (BorderedWP.markedImage (ρ i))).map (MulAut.conj (Q i)).toMonoidHom =
          Deck (cutSurface (S.group g n hg X) l K (z i)) := by
  obtain ⟨ρ,hY⟩ := exists_prescribed_piece_representations A hc W₀ Slices D st x Y
  obtain ⟨q,Γ,cut,C,P,σ,hΓ,hDeck,hSimple,hCut,hC,hP,hCusp⟩ :=
    actual_prescribed_parent_with_original_marking (W₀ := W₀) (ρ := ρ) (τ := τ)
      hg hAtlas hConn hEuler root
  let M : CofiniteSurfaceGroup := ⟨FN.markedImage σ,σ.property.cofinite⟩
  have hM : Γ = M := Subtype.ext hΓ.symm
  subst Γ
  let l := surfaceLift (FN.markedImage σ)
  let _ : DiscreteTopology l.group := lift_discrete (Deck (FN.markedImage σ)) l
  let _ : IsCancelSMul (Deck (FN.markedImage σ)) ℍ :=
    native_free_of_torsionFree (Deck (FN.markedImage σ)) (FN.markedImage σ).property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck (FN.markedImage σ)) l
  have hp (e : Fin r) : (cut e).period ≤ W := (hCut e).1 ▸ hW e
  obtain ⟨v,T,hT,hL,_hTrace,hOpen,hPieces,_hCusps⟩ :=
    actual_marked_sewn_psl_window_transport A hc W₀ hg β hLabels σ l cut hSimple W hp
  choose w hw using fun i : Fin D.components => componentRegion_nonempty (FN.markedImage σ) cut (C i)
  let X := (W₀.typeData g n hg).moduli (toUnmarkedClass σ)
  refine ⟨ρ,X,v,(fun i => T * q i),(fun i => T • w i),fun e => (hL e).trans (hCut e).1,?_⟩
  intro i
  have hOpen' : T • w i ∈ (fun y : ℍ => T • y) '' cutOpen (FN.markedImage σ) cut :=
    ⟨w i,(hw i).1,rfl⟩
  have hPiece := hPieces (C i) (w i) (hw i)
  refine ⟨hY i,hOpen ▸ hOpen',?_,?_⟩
  · rw [← hPiece.1,(hC i).2.1,PrescribedGraphFrames.placedClosedCore,image_image]
    exact image_congr (fun y _ => (mul_smul T (q i) y).symm)
  · have he : (MulAut.conj T).toMonoidHom.comp (MulAut.conj (q i)).toMonoidHom =
        (MulAut.conj (T * q i)).toMonoidHom := by
      ext a
      change T * (q i * a * (q i)⁻¹) * T⁻¹ = (T*q i) * a * (T*q i)⁻¹
      group
    have hGroup := hPiece.2
    rw [(hC i).2.2] at hGroup
    change (((Deck (BorderedWP.markedImage (ρ i))).map (MulAut.conj (q i)).toMonoidHom).map
        (MulAut.conj T).toMonoidHom) = _ at hGroup
    simpa only [Subgroup.map_map,he] using hGroup

end WP.V5.Stage1.DisjointCarriers
