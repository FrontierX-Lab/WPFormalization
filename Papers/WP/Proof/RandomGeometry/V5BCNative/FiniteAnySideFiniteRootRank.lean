import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPhysicalLeafSlots

/-! Read the successor's natural physical leaf rank without unfolding
the surrounding dependent angular-chart data. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot

def nextFiniteLeafRank (d : FiniteForestSeed) (k : Fin ((fullForestTree d).1.numLeaves + 1)) : ℕ :=
  (successorPhysicalLeafRank d k).val

theorem nextFiniteLeafRank_eq (d : FiniteForestSeed) (k : Fin ((fullForestTree d).1.numLeaves + 1)) :
    nextFiniteLeafRank d k = (successorPhysicalLeafRank d k).val := rfl

attribute [irreducible] nextFiniteLeafRank

theorem nextFiniteLeafRank_injective (d : FiniteForestSeed) :
    Function.Injective (nextFiniteLeafRank d) := by
  intro k l h
  let E := successorPhysicalLeafRank d
  apply E.injective
  apply Fin.ext
  exact (nextFiniteLeafRank_eq d k).symm.trans (h.trans (nextFiniteLeafRank_eq d l))

end WP.V5.Brownian.BC.FiniteForestCoding
