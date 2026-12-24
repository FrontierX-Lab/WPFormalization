import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeStableBoundaryRelabel

/-! The original stable mixed WP slice is invariant under permutation of
its labelled boundary lengths and marking. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.BoundaryRelabelProposal.Classical
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

/-- The original stable boundary relabelling with its WP measure and
conjugacy of the represented groups. -/
theorem stable_boundary_relabel
    {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
    {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
    (g n:ℕ)(st:WP.Stable g n) :
    ∀(L:Fin n→ℝ)(hL:∀i,0≤L i)(sigma:Equiv.Perm (Fin n)),
      ∃e:G.Moduli g n L≃ᵐG.Moduli g n (L∘sigma),
        MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n (L∘sigma)) ∧
        ∀(rho:BorderedWP.MarkedRepresentation (W0.typeData g n st).referencePeripheral L)
          (tau:BorderedWP.MarkedRepresentation (W0.typeData g n st).referencePeripheral (L∘sigma)),
          e ((S.typeSource g n st).toOriginal L hL (BorderedWP.toModuli rho))=
            (S.typeSource g n st).toOriginal (L∘sigma) (fun i=>hL (sigma i))
              (BorderedWP.toModuli tau) →
          ∃C:PSL2,(BorderedWP.markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=
            (BorderedWP.markedImage tau).val.group := by
  exact WP.V5.BoundaryRelabelProposal.native_stable_boundary_relabel W0 S st

#print axioms stable_boundary_relabel

end WP.V5.BoundaryRelabelProposal.Classical
