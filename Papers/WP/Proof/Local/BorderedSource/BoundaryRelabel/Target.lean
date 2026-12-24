import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! Uninhabited ordinary geometric proposal only. Stable types are explicit.
No WP measure transport is inferred from equality of total volumes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.BoundaryRelabelProposal
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- Minimal full-measure geometric boundary-reindexing scope for unlabeled
actual frame observables. It retains the SAME original G measures and the
actual represented PSL groups. No test, fibre, bound, MI or statistic occurs.
This is a pure target, NOT a theorem, axiom, field, instance or inhabitant. -/
def StableBoundaryRelabelTarget (g n:ℕ)(st:WP.Stable g n) : Prop :=
  ∀(L:Fin n→ℝ)(hL:∀i,0≤L i)(sigma:Equiv.Perm (Fin n)),
    ∃e:G.Moduli g n L≃ᵐG.Moduli g n (L∘sigma),
      MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n (L∘sigma)) ∧
      ∀(rho:BorderedWP.MarkedRepresentation (W0.typeData g n st).referencePeripheral L)
        (tau:BorderedWP.MarkedRepresentation (W0.typeData g n st).referencePeripheral (L∘sigma)),
        e ((S.typeSource g n st).toOriginal L hL (BorderedWP.toModuli rho))=
          (S.typeSource g n st).toOriginal (L∘sigma) (fun i=>hL (sigma i))
            (BorderedWP.toModuli tau) →
        ∃C:PSL2,(BorderedWP.markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=
          (BorderedWP.markedImage tau).val.group

end WP.V5.BoundaryRelabelProposal
