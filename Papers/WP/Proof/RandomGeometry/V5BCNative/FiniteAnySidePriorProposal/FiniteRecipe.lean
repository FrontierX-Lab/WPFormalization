import Papers.WP.Proof.RandomGeometry.V5BCNative.MarkedForwardRootRecipe.Recipe
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.GraftedComplex
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteUniformRootMark.AreaDictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.TriangleRegion

/-! The author's explicit finite root recipe as an actual full forest.
No source law identity is assumed.  The normalized angular law is formed
before sampling all ordinary children and conditioning the true total size. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteAnySidePriorProposal
open Common VertexRoot MarkedForwardRootRecipe MeasureTheory Set
open scoped ENNReal

/-- No-red plus canonical-red/uniform-slot root, with the literal original
associated-vertex/corner/area kernel and all K ordinary pi/2 children. -/
def authorFiniteForestLaw : Measure FiniteForestSeed :=
  forwardRootDecorationQ.bind attachOrdinaryChildren

def authorRootNormalizer (n : ℕ) : ℝ≥0∞ :=
  authorFiniteForestLaw {d | forestLeafCount d = n}

/-- The total n includes the possible real red root leaf, but excludes
all children's artificial incoming leaves. Native N is n-1. -/
def authorConditionedForestLaw (n : ℕ) : Measure FiniteForestSeed :=
  (authorRootNormalizer n)⁻¹ •
    authorFiniteForestLaw.restrict {d | forestLeafCount d = n}

theorem actual_author_finiteForestLaw : authorFiniteForestLaw = finiteForestLaw := by
  rw [authorFiniteForestLaw, actual_forward_rootDecorationQ, finiteForestLaw]

theorem actual_author_rootNormalizer (n : ℕ) : authorRootNormalizer n = rootNormalizer n := by
  rw [authorRootNormalizer, actual_author_finiteForestLaw, rootNormalizer]

theorem actual_author_conditionedForestLaw (n : ℕ) :
    authorConditionedForestLaw n = finiteConditionedForestLaw n := by
  rw [authorConditionedForestLaw, actual_author_rootNormalizer,
    actual_author_finiteForestLaw, finiteConditionedForestLaw]

end WP.V5.Brownian.BC.FiniteAnySidePriorProposal
