import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.HalfType
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.StarCarrier
namespace WP.V5.Brownian.BC.RootCone
end WP.V5.Brownian.BC.RootCone
namespace WP.V5.Brownian.BC.SourceTail
end WP.V5.Brownian.BC.SourceTail
namespace WP.V5.Brownian.BC.FixedCutProduct
end WP.V5.Brownian.BC.FixedCutProduct

/-! TYPE-ONLY proposal of the independently published modified P0 root recipe.
All K black ports are offspring; there is no forced/artificial parent slot.
No theorem or ordinary leaf asserts this proposal and no result uses it. -/
noncomputable section
namespace WP.V5.Brownian.BC.P0RootProposal
open Common RootCone SourceTail FixedCutProduct
open WP.V5.Brownian.BC.Geometry MeasureTheory Set
open VertexRoot hiding halfType
open scoped ENNReal

abbrev rootType : SpineType := ⟨0,⟨le_rfl,Real.pi_pos⟩⟩

abbrev OtherBlackPort (p : PatchShape) (I : BlackPort p) := {j : BlackPort p // j≠I}
instance (p : PatchShape) (I : BlackPort p) : Fintype (OtherBlackPort p I) := Fintype.ofFinite _

abbrev RootInfiniteSeed := Σ p : PatchShape, Coordinates p.shape ×
  (Σ I : BlackPort p,(OtherBlackPort p I → FiniteTree) × Spine (Real.pi/2))

/-- Literal actual incoming-red-root patch measure, including the K=1
singleton red root. This is not the adjacent cubic head. -/
def redRootPatchMeasure : Measure RootBlobSeed :=
  rootPatchMeasure.restrict {d | RootPortRed d.1}

/-- K-bias of the actual root-red angular cells, not ordinary K-1 and not
the paper's bounded area bias or any-side q. -/
def mutantRootRaw : Measure RootBlobSeed :=
  redRootPatchMeasure.withDensity (fun d => (blackPorts d.1 : ℝ≥0∞))

/-- Normalization is exactly the integral of the literal K-biased measure.
Its positive/finite mass is a stated conclusion of the proposed prior core,
not silently supplied by this definition. -/
def mutantRootMeasure : Measure RootBlobSeed :=
  (mutantRootRaw univ)⁻¹ • mutantRootRaw

def uniformBlackPort (p : PatchShape) : Measure (BlackPort p) :=
  (blackPorts p : ℝ≥0∞)⁻¹ • Measure.count

/-- Every OTHER black port receives the full ordinary critical pi/2 tree;
the selected port receives the same whole pi/2 Source, with its first step. -/
def attachAt (S : ClassicalSpineSource halfType) (d : RootBlobSeed) (I : BlackPort d.1) :
    Measure RootInfiniteSeed :=
  ((Measure.pi (fun _ : OtherBlackPort d.1 I => criticalTreeMeasure (Real.pi/2))).prod S.probability).map
    (fun q => ⟨d.1,(d.2,⟨I,q⟩)⟩)

def attach (S : ClassicalSpineSource halfType) (d : RootBlobSeed) : Measure RootInfiniteSeed :=
  (uniformBlackPort d.1).bind (attachAt S d)

def modifiedRootLaw (S : ClassicalSpineSource halfType) : Measure RootInfiniteSeed :=
  mutantRootMeasure.bind (attach S)

def patchCode (d : RootInfiniteSeed) : Code := .inl ⟨d.1.shape,d.2.1⟩
def patchInterior (d : RootInfiniteSeed) (i : InteriorIndex d.1) : Vertex (patchCode d) :=
  interiorGeometricVertex d.1 d.2.1 i

def patchStub (d : RootInfiniteSeed) (j : BlackPort d.1) : Vertex (patchCode d) :=
  vertexIndexEquiv ⟨d.1.shape,d.2.1⟩ (vertexPartitionEquiv d.1.shape (Sum.inr j.val))

end WP.V5.Brownian.BC.P0RootProposal
