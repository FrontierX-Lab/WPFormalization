import Papers.WP.Proof.Local.DisjointCarriers.PrescribedWPMarkedWindow

/-! The original prescribed cut descriptor, obtained from the same marked
window with its physical cusp and cuff assignments. -/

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
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (hc : CompleteAmbient A)
  {S : SourceBundle A hc} (W₀ : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ i, Stable (D.genus i) (D.boundaryCount i))

open WP.V5.Local.WordMinimum GraphSeam WP.V5.Stage1.ReferenceCutModel
open WP.V5.Spectral.ActualCuspCountProof
open FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory

/-- The sewn original WP sample lies in the prescribed actual cut fibre,
with the full original descriptor and the placed prescribed child cores. -/
theorem exists_original_wp_window_with_prescribed_descriptor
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
      (p : ActualPoint A hc β D W)
      (a : (actualDescriptor A hc β D W p).Isomorphism D)
      (Q : Fin D.components → PSL2),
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
      ∀ i, (Slices.typeSource _ _ (st i)).toOriginal (D.boundaryLengths x.val i)
          (cutLengthFace D x i).nonnegative (BorderedWP.toModuli (ρ i)) = Y i ∧
        ∃ (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group K),
          componentEquiv l.group κ hi hs hd hf (β p.1)
              (factoryVertex l.group K z hz) = a.vertexEquiv.symm i ∧
          pieceDomain l.group K z = (Homeomorph.smul (Q i)) '' coreDomain (ρ i).val.hom.range ∧
          (Deck (BorderedWP.markedImage (ρ i))).map (MulAut.conj (Q i)).toMonoidHom =
            Deck (cutSurface (S.group g n hg p.1) l K z) := by
  obtain ⟨ρ,p,a,Q,z,hLen,hz,hPiece,_hSides,_hCusps⟩ :=
    exists_original_wp_window_with_prescribed_marked_walls A hc W₀ Slices D st
      hg β hLabels hAtlas hConn hEuler root x τ W hW Y
  refine ⟨ρ,p,a,Q,hLen,?_⟩
  intro i
  exact ⟨(hPiece i).1,z i,hz i,(hPiece i).2.1,(hPiece i).2.2⟩

end WP.V5.Stage1.DisjointCarriers
