import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Papers.WP.Proof.Local.DecoratedCut.Relabelling

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.GenuineChildCut
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

def representedBy (t : CutModuli (W0 := W0) (D := D) S st) (c : Fin D.components)
    (rho : PieceRepresentation W0 D st t.1.val c) : Prop :=
  (S.typeSource _ _ (st c)).toOriginal _
    (cutLengthFace D t.1 c).nonnegative (BorderedWP.toModuli rho) = t.2 c

/-- A genuine descriptor isomorphism transports each original cusp and
both signed half-sides, with no edge-label permutation. -/
def boundaryMap {E : MulticurveCutData n r} (a : MulticurveCutData.Isomorphism D E)
    (c : Fin D.components) : D.Boundary c → E.Boundary (a.vertexEquiv c)
  | Sum.inl j => Sum.inl ⟨j.val, by rw [← a.cusp_eq, j.property]⟩
  | Sum.inr e => Sum.inr ⟨(e.val.1, if a.flip e.val.1 then e.val.2.rev else e.val.2),
      by rw [← a.edge_eq, e.property]⟩

/-- The only finite graph ambiguity: edge labels and original cusp labels are
fixed; vertices can permute and each edge can reverse its two sides. -/
def boundaryRelabel (a : MulticurveCutData.Isomorphism D D)
    (c : Fin D.components) :
    D.Boundary c → D.Boundary (a.vertexEquiv c)
  | Sum.inl j => Sum.inl ⟨j.val, by rw [← a.cusp_eq, j.property]⟩
  | Sum.inr e => Sum.inr ⟨(e.val.1, if a.flip e.val.1 then e.val.2.rev else e.val.2),
      by rw [← a.edge_eq, e.property]⟩

def boundaryIndexRelabel (a : MulticurveCutData.Isomorphism D D)
    (c : Fin D.components) (j : Fin (D.boundaryCount c)) :
    Fin (D.boundaryCount (a.vertexEquiv c)) :=
  Fintype.equivFin _ (boundaryRelabel D a c ((Fintype.equivFin _).symm j))

/-- Actual orientation-preserving core isometry and every labelled peripheral
class implement the graph relabelling. This relation contains loop-side flips;
it never permits an edge permutation. No arbitrary free group decoder occurs. -/
def PhysicalRelabel (t u : CutModuli (W0 := W0) (D := D) S st) : Prop :=
  t.1.val = u.1.val ∧
  ∃ a : MulticurveCutData.Isomorphism D D,
    ∀ c, ∃ (rho : PieceRepresentation W0 D st t.1.val c)
      (sigma : PieceRepresentation W0 D st u.1.val (a.vertexEquiv c)) (q : PSL2),
      representedBy W0 S D st t c rho ∧ representedBy W0 S D st u (a.vertexEquiv c) sigma ∧
      (BorderedWP.markedImage rho).val.group.map (MulAut.conj q).toMonoidHom =
        (BorderedWP.markedImage sigma).val.group ∧
      ∀ j : Fin (D.boundaryCount c),
        WP.V5.DecoratedCutCandidate.PeripheralDeckConjugate (BorderedWP.markedImage sigma)
          (q * rho.val.hom ((pieceReference W0 D st c).generator j) * q⁻¹)
          (sigma.val.hom ((pieceReference W0 D st (a.vertexEquiv c)).generator
            (boundaryIndexRelabel D a c j)))

def InvariantObservable (psi : CutModuli (W0 := W0) (D := D) S st → ℝ≥0∞) : Prop :=
  ∀ t u, PhysicalRelabel W0 S D st t u → psi t = psi u

end WP.V5.GenuineChildCut
