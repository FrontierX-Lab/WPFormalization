import Papers.WP.Proof.RandomGeometry.V5BCNative.P0RootProposal.Representation

/-! TYPE-ONLY author's modified Kesten ancestor recipe, with its literal
red-incoming angular cells. No native rootPatch reindexing is a prior field.
No current-paper area/Palm/limit assertion occurs here. -/
noncomputable section
namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common RootCone SourceTail FixedCutProduct P0RootProposal
open WP.V5.Brownian.BC.Geometry VertexRoot MeasureTheory Set
open scoped ENNReal

/-- An actual shape rooted at its distinguished real red incoming leaf. -/
def redPatch (s : Shape) : PatchShape := ⟨s,some (Sum.inl ())⟩

def authorCell (s : Shape) : Measure RootBlobSeed :=
  (patchCellMeasure (redPatch s)).map (fun x => (⟨redPatch s,x⟩ : RootBlobSeed))

/-- Literal sum of K*q^K times the actual red-incoming angular fibre.
K=s.numLeaves>=1, including nil's K1singleton. No scalar PMF is invented. -/
def authorRootRaw : Measure RootBlobSeed :=
  Measure.sum (fun s : Shape =>
    ((s.numLeaves : ℝ≥0∞)*ENNReal.ofReal (ordinaryQ^s.numLeaves)) • authorCell s)

def authorRootMeasure : Measure RootBlobSeed :=
  (authorRootRaw univ)⁻¹ • authorRootRaw

def authorModifiedRootLaw (S : ClassicalSpineSource FixedCutProduct.halfType) : Measure RootInfiniteSeed :=
  authorRootMeasure.bind (attach S)

/-- Unasserted TYPE-ONLY prior core. BC Def15/18, Eq37/39 and Prop21 pp46--48,
50--52: modified Kesten root, ALL K children and one uniformly mutant child,
uniform actual blob angle assignments, all other ordinary pi/2 children.
The native rootPatch measure equality is deliberately NOT a premise/field.
No theorem currently asserts this proposition. -/
def PriorAuthorRootFactorization (S0 : ClassicalSpineSource rootType)
    (S : ClassicalSpineSource FixedCutProduct.halfType) : Prop :=
  0 < authorRootRaw univ ∧ authorRootRaw univ < ∞ ∧ Measurable (attach S) ∧
  ∃ joint : Measure (Spine 0 × RootInfiniteSeed),IsProbabilityMeasure joint ∧
    joint.map Prod.fst=S0.probability ∧ joint.map Prod.snd=authorModifiedRootLaw S ∧
    ∀ᵐ q ∂joint,RootRepresents q.1 q.2

end WP.V5.Brownian.BC.P0AuthorRebase
