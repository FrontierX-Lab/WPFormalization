import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.HalfType
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Pack
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0RootProposal.Objects

/-! No assertion of this precise prior-result candidate is made. Original
root component / corners / lambda gauge and all complete children are literal.
The current-paper tau-recording and Palm/area transfers are not in its scope. -/
noncomputable section
namespace WP.V5.Brownian.BC.P0RootProposal
open Common RootCone SourceTail FixedCutProduct
open WP.V5.Brownian.BC.Geometry MeasureTheory Set
open VertexRoot hiding halfType
open scoped ENNReal

def WholeRoot (w : Spine 0) (d : RootInfiniteSeed) : Prop :=
  ∀ v : Vertex (.inr w),
    blobProjection (.inr w) v=blobProjection (.inr w) (rootVertex (.inr w)) ↔
      ∃ i : InteriorIndex d.1,v.val=(patchInterior d i).val

def RootCoordinates (w : Spine 0) (d : RootInfiniteSeed) : Prop :=
  ∀ i : InteriorIndex d.1,∃ v : Vertex (.inr w),
    v.val=(patchInterior d i).val ∧
    vertexAngles (.inr w) v=vertexAngles (patchCode d) (patchInterior d i) ∧
    incomingLabel (.inr w) v=incomingLabel (patchCode d) (patchInterior d i)

def RootBoundary (w : Spine 0) (d : RootInfiniteSeed) : Prop :=
  ∀ j : BlackPort d.1,∃ v : Vertex (.inr w),
    v.val=(patchStub d j).val ∧ incomingLabel (.inr w) v=incomingLabel (patchCode d) (patchStub d j) ∧
    ∀ (i : InteriorIndex d.1) (a b : Fin 3),
      Paired (patchCode d) (patchInterior d i) a (patchStub d j) b →
      ∃ u : Vertex (.inr w),u.val=(patchInterior d i).val ∧ CutPair (.inr w) u a v b

open Classical in
def WholeRootChildren (w : Spine 0) (d : RootInfiniteSeed) : Prop :=
  ∀ j : BlackPort d.1,∃ (path : List Bool) (L : ℝ),
    (patchStub d j).val=some path ∧ L=incomingLabel (patchCode d) (patchStub d j) ∧
    if h : j=d.2.2.1 then
      ∃ m : ℕ,trace (.inr w) path=some (.spine m,L) ∧
        ∀ n : ℕ,d.2.2.2.2.val n=w.val (m+n)
    else
      ∃ t : AngleTree,trace (.inr w) path=some (.finite t,L) ∧
        ComponentPruning.packAngleTree t=d.2.2.2.1 ⟨j,h⟩

def RootRepresents (w : Spine 0) (d : RootInfiniteSeed) : Prop :=
  RootPortRed d.1 ∧ BlobPatchCell d.1 d.2.1 ∧
  WholeRoot w d ∧ RootCoordinates w d ∧ RootBoundary w d ∧ WholeRootChildren w d

/-- TYPE-ONLY BC Prop21 candidate, with explicit original P0 root and all K
ports. This definition asserts nothing, supplies no new field or instance,
and is not a premise of any OWN proof. Existing ordinary pi/2 approval does
not approve it. Root must independently check the complete primary scope. -/
def PriorModifiedInfiniteRootFactorization (S0 : ClassicalSpineSource rootType)
    (S : ClassicalSpineSource halfType) : Prop :=
  0 < mutantRootRaw univ ∧ mutantRootRaw univ < ∞ ∧ Measurable (attach S) ∧
  ∃ joint : Measure (Spine 0 × RootInfiniteSeed),IsProbabilityMeasure joint ∧
    joint.map Prod.fst=S0.probability ∧ joint.map Prod.snd=modifiedRootLaw S ∧
    ∀ᵐ q ∂joint,RootRepresents q.1 q.2

end WP.V5.Brownian.BC.P0RootProposal
