import Papers.WP.Proof.Local.RootWindow.Primitive
import Papers.WP.Proof.Local.FixedTuple.LegacyTopology
import Papers.WP.Proof.Local.TupleIntegral.WindowTests

/-! Fixed ACTUAL subgroup tuple observables. A fixed intrinsic tuple subset
is an ordinary index restriction, not an interface claim that it is the
paper's full-support locus. The latter geometric identification stays open. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Local.FixedTuple
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- Countable ordered distinct primitive ACTUAL deck tuples. Both inverse
orientations and parabolics remain in the literal PSL subgroup. -/
abbrev PrimitiveDeckTuple (Gamma : SurfaceGroup) (j : ℕ) :=
  {a : Fin j → Deck Gamma // Function.Injective a ∧
    ∀ i, IsPrimitiveIn Gamma.val.group (a i : PSL2)}

instance primitiveDeckTuple_countable (Gamma : SurfaceGroup) (j : ℕ) :
    Countable (PrimitiveDeckTuple Gamma j) := inferInstance

def readTuple (Gamma : SurfaceGroup) (j : ℕ) (h : PSL2)
    (a : PrimitiveDeckTuple Gamma j) : Fin j → PSL2 :=
  fun i => h⁻¹*(a.val i : PSL2)*h

def windowFrames (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (a : PrimitiveDeckTuple Gamma j) : Set PSL2 :=
  {h | ∀ i, readTuple Gamma j h a i ∈ window R}

/-- Literal nonnegative tuple sum over the fixed ACTUAL deck catalogue.
No integrability, finite-area or positive-arity premise is built into it. -/
def tupleSum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (f : (Fin j → PSL2) → ℝ≥0∞) (h : PSL2) : ℝ≥0∞ :=
  ∑' a : PrimitiveDeckTuple Gamma j,
    if a ∈ S then (windowFrames Gamma R j a).indicator (fun h => f (readTuple Gamma j h a)) h else 0

end WP.V5.Local.FixedTuple
