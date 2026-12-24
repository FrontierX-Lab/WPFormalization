import Papers.WP.Proof.Local.DecoratedCut.Objects

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.DecoratedCutCandidate
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  {T : MulticurveTopology.{u,v,w,z} G H} {g n r : ℕ} (o : T.Orbit g n r)

abbrev pieceReference (c : Fin (T.cut o).components) :=
  (W0.typeData ((T.cut o).genus c) ((T.cut o).boundaryCount c)
    (T.cut_stable o c)).referencePeripheral

abbrev PieceRepresentation (x : Fin r → ℝ) (c : Fin (T.cut o).components) :=
  BorderedWP.MarkedRepresentation (pieceReference W0 o c) ((T.cut o).boundaryLengths x c)

def representedBy (t : CutModuli (W0 := W0) (o := o) S) (c : Fin (T.cut o).components)
    (rho : PieceRepresentation W0 o t.1.val c) : Prop :=
  (S.typeSource _ _ (T.cut_stable o c)).toOriginal _
    (cutLengthFace o t.1 c).nonnegative (BorderedWP.toModuli rho) = t.2 c

/-- The only finite graph ambiguity: edge labels and original cusp labels are
fixed; vertices can permute and each edge can reverse its two sides. -/
def boundaryRelabel (a : MulticurveCutData.Isomorphism (T.cut o) (T.cut o))
    (c : Fin (T.cut o).components) :
    (T.cut o).Boundary c → (T.cut o).Boundary (a.vertexEquiv c)
  | Sum.inl j => Sum.inl ⟨j.val, by rw [← a.cusp_eq, j.property]⟩
  | Sum.inr e => Sum.inr ⟨(e.val.1, if a.flip e.val.1 then e.val.2.rev else e.val.2),
      by rw [← a.edge_eq, e.property]⟩

def boundaryIndexRelabel (a : MulticurveCutData.Isomorphism (T.cut o) (T.cut o))
    (c : Fin (T.cut o).components) (j : Fin ((T.cut o).boundaryCount c)) :
    Fin ((T.cut o).boundaryCount (a.vertexEquiv c)) :=
  Fintype.equivFin _ (boundaryRelabel o a c ((Fintype.equivFin _).symm j))

/-- Conjugacy/inversion INSIDE the actual target subgroup, not just equal
physical length or ambient conjugacy of individual hyperbolic elements. -/
def PeripheralDeckConjugate (Gamma : SurfaceGroup) (a b : PSL2) : Prop :=
  ∃ d : Gamma.val.group, a = d.val * b * d.val⁻¹ ∨ a = d.val * b⁻¹ * d.val⁻¹

/-- Actual orientation-preserving core isometry and every labelled peripheral
class implement the graph relabelling. This relation contains loop-side flips;
it never permits an edge permutation. No arbitrary free group decoder occurs. -/
def PhysicalRelabel (t u : CutModuli (W0 := W0) (o := o) S) : Prop :=
  t.1.val = u.1.val ∧
  ∃ a : MulticurveCutData.Isomorphism (T.cut o) (T.cut o),
    ∀ c, ∃ (rho : PieceRepresentation W0 o t.1.val c)
      (sigma : PieceRepresentation W0 o u.1.val (a.vertexEquiv c)) (q : PSL2),
      representedBy W0 S o t c rho ∧ representedBy W0 S o u (a.vertexEquiv c) sigma ∧
      (BorderedWP.markedImage rho).val.group.map (MulAut.conj q).toMonoidHom =
        (BorderedWP.markedImage sigma).val.group ∧
      ∀ j : Fin ((T.cut o).boundaryCount c),
        PeripheralDeckConjugate (BorderedWP.markedImage sigma)
          (q * rho.val.hom ((pieceReference W0 o c).generator j) * q⁻¹)
          (sigma.val.hom ((pieceReference W0 o (a.vertexEquiv c)).generator
            (boundaryIndexRelabel o a c j)))

def InvariantObservable (psi : CutModuli (W0 := W0) (o := o) S → ℝ≥0∞) : Prop :=
  ∀ t u, PhysicalRelabel W0 S o t u → psi t = psi u

end WP.V5.DecoratedCutCandidate
