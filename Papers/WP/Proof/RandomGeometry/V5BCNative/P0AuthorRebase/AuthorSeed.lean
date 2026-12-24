import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftValid

/-! The full product inputs, retaining the independent finite tree at the selected leaf. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common P0RootProposal MeasureTheory Set VertexRoot RootForestAddresses
open scoped ENNReal

scoped instance seedLeafSpace (s : Shape) : MeasurableSpace (LeafNodeIndex s) := ⊤

scoped instance seedLeafSingleton (s : Shape) : MeasurableSingletonClass (LeafNodeIndex s) :=
  ⟨fun _ => trivial⟩

abbrev sourceSeed := Σ s : Shape, Coordinates s × LeafNodeIndex s ×
  (LeafNodeIndex s → FiniteTree) × Spine (Real.pi / 2)

def sourceGraft (z : sourceSeed) : RootInfiniteSeed :=
  graftSeed z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def sourceSeedLaw (S : ClassicalSpineSource FixedCutProduct.halfType) : Measure sourceSeed :=
  (authorRootRaw univ)⁻¹ • Measure.sum (fun s : Shape =>
    (ENNReal.ofReal ordinaryQ ^ s.numLeaves) • Measure.sum (fun i : LeafNodeIndex s =>
      ((patchCellMeasure (redPatch s)).prod
        ((Measure.pi (fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2))).prod
          S.probability)).map (fun q => (⟨s,q.1,i,q.2⟩ : sourceSeed))))

end WP.V5.Brownian.BC.P0AuthorRebase
