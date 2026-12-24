import Papers.WP.Proof.Local.DisjointCarriers.MarkedWindowTransport
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! Transport the actual PSL cut and its original chamber stabilizers
into one original WP point, preserving the named physical waist family
and the cofinite marking's peripheral labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.ActualCutFibre
open WP.V5
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ConjugateExponentProof
open WP.V5.Stage1.ReferenceCutModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) {g n : ℕ} (hg : Stable g n)

/-- Every prescribed original WP child tuple has marked representatives
on the original length face. -/
theorem exists_prescribed_piece_representations (Slices : BorderedSource.ClassicalBorderedSlices W₀)
    {r : ℕ} (D : MulticurveCutData n r) (st : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (x : GenuineChildCut.PositiveLengths r) (Y : GenuineChildCut.PieceTuple (G := G) D x.val) :
    ∃ ρ : ∀ i, GenuineChildCut.PieceRepresentation W₀ D st x.val i,
      ∀ i, (Slices.typeSource _ _ (st i)).toOriginal (D.boundaryLengths x.val i)
        (GenuineChildCut.cutLengthFace D x i).nonnegative (BorderedWP.toModuli (ρ i)) = Y i := by
  classical
  have hRep (i : Fin D.components) :
      ∃ a : GenuineChildCut.PieceRepresentation W₀ D st x.val i,
        (Slices.typeSource _ _ (st i)).toOriginal (D.boundaryLengths x.val i)
          (GenuineChildCut.cutLengthFace D x i).nonnegative (BorderedWP.toModuli a) = Y i := by
    let E := (Slices.typeSource _ _ (st i)).toOriginal (D.boundaryLengths x.val i)
      (GenuineChildCut.cutLengthFace D x i).nonnegative
    obtain ⟨a,ha⟩ := Quot.exists_rep (E.symm (Y i))
    refine ⟨a,?_⟩
    change E (BorderedWP.toModuli a) = Y i
    change BorderedWP.toModuli a = E.symm (Y i) at ha
    rw [ha,E.apply_symm_apply]
  choose ρ hρ using hRep
  exact ⟨ρ,hρ⟩

/-- The effective sewn parent gives the same original WP window and
the same closed components. Each placement maps its true deck
stabilizer to the stabilizer computed by the original WP cut. -/
theorem actual_marked_sewn_psl_window_transport
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hcA β W₀ hg)
    (ρ : MarkedRepresentation (W₀.typeData g n hg).referencePeripheral)
    (l : SL2Lift (Deck (FN.markedImage ρ)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {r : ℕ} (cut : Fin r → PSLAxis (FN.markedImage ρ))
    (hs : IsSimpleCut (FN.markedImage ρ) cut)
    (W : ℝ) (hW : ∀ i, (cut i).period ≤ W) :
    let S := W₀.typeData g n hg
    let X := S.moduli (toUnmarkedClass ρ)
    let B := A.model g n X
    let m := chosenSourceLift B.surface
    let _ := source_lift_discrete B.surface m
    let _ := source_lift_free B.surface m
    let Γ := FN.markedImage ρ
    ∃ (σ : Window B r W) (C : PSL2)
      (hC : (Deck Γ).map (MulAut.conj C).toMonoidHom = Deck (SB.group g n hg X)),
      let ξ := nativeTuple B (hcA g n X) m σ
      let κ := prescribedNativeTuple Γ l cut
      let J := FiniteCut.MarkedCut.orderedCut m.group ξ
      (∀ i, B.curves.length (σ.val i) = (cut i).period) ∧
      (∀ i, Classes.trace m.group (ξ i) =
        completeLiftedConjugacy Γ (SB.group g n hg X) l m C hC '' Classes.trace l.group (κ i)) ∧
      ((fun z : ℍ => C • z) '' CutTree.cutOpen Γ cut = FiniteCut.cutOpen m.group J) ∧
      (∀ (c : Vertex Γ cut) (z : ℍ), z ∈ componentRegion Γ cut c →
        (fun y : ℍ => C • y) '' closure (componentRegion Γ cut c) =
          FiniteCut.pieceDomain m.group J (C • z) ∧
        (Deck (componentSurface Γ cut c)).map (MulAut.conj C).toMonoidHom =
          Deck (cutSurface (SB.group g n hg X) m J (C • z))) ∧
      ∀ j, ∃ d : sourceDeck B.surface,
        let a : PSL2 := (m.equivalence (cuspClassPrimitive m.group (β X j)).val).val
        let b : PSL2 := C * ρ.val.hom (S.referencePeripheral.generator j) * C⁻¹
        a = d.val * b * d.val⁻¹ ∨ a = d.val * b⁻¹ * d.val⁻¹ := by
  let Γ := FN.markedImage ρ
  let κ := prescribedNativeTuple Γ l cut
  let F := FiniteCut.MarkedCut.orderedCut l.group κ
  obtain ⟨hκ,hSimple,hDisj⟩ := prescribedNativeTuple_simple_disjoint Γ l cut hs
  have hPeriod (i : Fin r) : Classes.length l.group (κ i) = (cut i).period :=
    prescribedNativeTuple_length Γ l cut i
  have hLen (i : Fin r) : Classes.length l.group (κ i) ≤ W := hPeriod i ▸ hW i
  obtain ⟨σ,C,hC,hLength,hTrace,hOpen,hPieces,hCusps⟩ :=
    actual_marked_sewn_window_transport A hcA W₀ hg β hLabels ρ l κ hκ hSimple hDisj W hLen
  have hCut : FiniteCut.cutOpen l.group F = CutTree.cutOpen Γ cut :=
    prescribedNativeTuple_cutOpen Γ l cut
  refine ⟨σ,C,hC,fun i => (hLength i).trans (hPeriod i),hTrace,hCut ▸ hOpen,?_,hCusps⟩
  intro c z hz
  have hzCut : z ∈ FiniteCut.cutOpen l.group F := hCut.symm ▸ hz.1
  have hDomain : FiniteCut.pieceDomain l.group (FiniteCut.MarkedCut.orderedCut l.group κ) z =
      closure (componentRegion Γ cut c) :=
    congrArg closure (prescribedNativeTuple_chamber_eq Γ l cut c hz)
  have hGroup : (cutSurface Γ l (FiniteCut.MarkedCut.orderedCut l.group κ) z).val.group =
      (componentSurface Γ cut c).val.group := prescribedNativeTuple_cutSurface_group Γ l cut c hz
  constructor
  · rw [← hDomain]
    exact (hPieces z hzCut).1
  · have hEq := (hPieces z hzCut).2
    rw [hGroup] at hEq
    exact hEq

end WP.V5.Stage1.DisjointCarriers
