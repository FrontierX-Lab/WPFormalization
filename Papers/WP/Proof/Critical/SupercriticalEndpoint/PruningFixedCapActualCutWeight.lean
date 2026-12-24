import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapCutReadout
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapCutIntegral
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CuspFirst

/-! Read the actual joint Q.7 weight on the precise cut component
specified by its genuine physical reindexed family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.ActualCutFibres WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps

universe u v w

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

theorem original_attachment_weight_at_actual_cut_child
    (S : ClassicalBorderedSlices W) {g n : ℕ} (D : MulticurveCutData n 1)
    (st : ∀ c, Stable (D.genus c) (D.boundaryCount c)) (c : Fin D.components)
    (hPlanar : D.genus c = 0) (lab : Fin 1 ≃ CarrierSide D c)
    (hs : Stable 0 (cuspCount D c + 1))
    (β : ∀ X : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (d : ℝ)
    (F : ∀ p : ActualPoint A hc β D d, PieceTuple (G := G) D (actualLengths A hc β D d p).val)
    (p : ActualPoint A hc β D d)
    (a : MulticurveCutData.Isomorphism (actualDescriptor A hc β D d p) D)
    (v : Fin (actualDescriptor A hc β D d p).components) (hv : a.vertexEquiv v = c)
    (hBranch : ReindexedPieceIdentification A hc β D d W S st p a v (F p (a.vertexEquiv v)))
    (Q : QuotientSurface.{0})
    (hQ : (actualPiece A hc β D d p v).model.surface = IntrinsicULift.liftSurface.{u} Q)
    (f : CoreGroup → ℝ≥0∞)
    (hfConj : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group → f Γ = f Δ)
    (hRead : ∀ (L : ℝ) (hL : 0 < L)
      (ρ : MarkedRepresentation (W.typeData 0 (cuspCount D c + 1) hs).referencePeripheral
        (carrierBoundaryLengths (cuspCount D c) (fun _ : Fin 1 => L))),
      f (representedCoreGroup _ _ ρ) =
        nativeFixedCapAttachmentMajorant M (cuspCount D c) hs L hL d
          (nativeSourcePoint S 0 (cuspCount D c) 1 hs (fun _ => L) (fun _ => hL) ρ)) :
    let k := cuspCount D c
    let x := actualLengths A hc β D d p
    let L := x.val 0
    let hL := x.property 0
    ∃ ρ : MarkedRepresentation (W.typeData 0 (k+1) hs).referencePeripheral
        (carrierBoundaryLengths k (fun _ : Fin 1 => L)),
      ∃ _ : CoreCoordinateRealization Q (markedImage ρ),
        cutIntrinsicNumericTest W S D st f hfConj c (decode A hc β D d W S st F p) =
          nativeFixedCapAttachmentMajorant M k hs L hL d
            (nativeSourcePoint S 0 k 1 hs (fun _ => L) (fun _ => hL) ρ) := by
  dsimp only
  let c₀ := a.vertexEquiv v
  let x := actualLengths A hc β D d p
  let L := x.val 0
  let t := decode A hc β D d W S st F p
  obtain ⟨ρ,C,hρ,_⟩ := hBranch
  have ht : representedBy W S D st t c₀ ρ := hρ
  let C' : CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage ρ) := hQ ▸ C
  have hCore (c' : Fin D.components) (hPlanar' : D.genus c' = 0)
      (lab' : Fin 1 ≃ CarrierSide D c') (hs' : Stable 0 (cuspCount D c' + 1))
      (ρ' : PieceRepresentation W D st x.val c')
      (C' : CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage ρ')) :
      ∃ τ : MarkedRepresentation (W.typeData 0 (cuspCount D c' + 1) hs').referencePeripheral
        (carrierBoundaryLengths (cuspCount D c') (fun _ : Fin 1 => L)),
        ∃ _ : CoreCoordinateRealization Q (markedImage τ),
          f (representedCoreGroup _ _ ρ') = f (representedCoreGroup _ _ τ) := by
    let e := cuspFirstOrdering D c' lab'
    have he : D.boundaryLengths x.val c' ∘ e =
        carrierBoundaryLengths (cuspCount D c') (fun _ : Fin 1 => L) := by
      rw [boundary_lengths_cusp_first D c' lab' x.val]
      exact congrArg (carrierBoundaryLengths (cuspCount D c')) (funext fun i =>
        congrArg x.val (Subsingleton.elim (edgeOf D c' lab' i) 0))
    exact exists_cusp_first_marked_child_with_numeric_readout S f hfConj
      (st c') hs' hPlanar' (D.boundaryLengths x.val c') _
      (cutLengthFace D x c').nonnegative e he Q ρ' C'
  have hc (c' : Fin D.components) (he : c₀ = c')
      (hp : D.genus c' = 0) (lab' : Fin 1 ≃ CarrierSide D c')
      (hs' : Stable 0 (cuspCount D c' + 1)) :
      ∃ τ : MarkedRepresentation (W.typeData 0 (cuspCount D c' + 1) hs').referencePeripheral
        (carrierBoundaryLengths (cuspCount D c') (fun _ : Fin 1 => L)),
        ∃ _ : CoreCoordinateRealization Q (markedImage τ),
          cutIntrinsicNumericTest W S D st f hfConj c' t = f (representedCoreGroup _ _ τ) := by
    subst c'
    obtain ⟨τ,Cτ,hτ⟩ := hCore c₀ hp lab' hs' ρ C'
    exact ⟨τ,Cτ,(cutIntrinsicNumericTest_of_representedBy W S D st f hfConj c₀ t ρ ht).trans hτ⟩
  obtain ⟨τ,Cτ,hτ⟩ := hc c hv hPlanar lab hs
  exact ⟨τ,Cτ,hτ.trans (hRead L (x.property 0) τ)⟩

end WP.V5.Stage1.PruningAttachment
