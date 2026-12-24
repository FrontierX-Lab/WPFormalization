import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideBaseProposal.Target

/-! OWN pointwise area augmentation: the TWO RECORDED corner ports fix the
root triangle rotation uniquely. No selection of a whole graph isomorphism,
local rotations at other vertices or a common lambda gauge is necessary. -/
noncomputable section
namespace WP.V5.Brownian.BC.AreaPointAugmentation
open Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry CyclicReroot

def markedPoint (q : MarkedCode) : Triangle := q.2.2.2.2
def forestPoint (d : FiniteForestSeed) : Triangle := d.2.1.2.2.2

def replaceMarkedPoint (q : MarkedCode) (z : Triangle) : MarkedCode :=
  ⟨q.1,(q.2.1,⟨q.2.2.1,(q.2.2.2.1,z)⟩)⟩

def replaceForestPoint (d : FiniteForestSeed) (z : Triangle) : FiniteForestSeed :=
  ⟨d.1,((d.2.1.1,⟨d.2.1.2.1,(d.2.1.2.2.1,z)⟩),d.2.2)⟩

def rootTurn (q : MarkedCode) (d : FiniteForestSeed) : Fin 3 :=
  finiteMarkedPort q - forestMarkedPort d

theorem actual_rotation_forced_by_ports :
    ∀ r j k : Fin 3, turnSide r j = k → r = j-k := by decide

theorem rootTurn_point_independent (q : MarkedCode) (d : FiniteForestSeed)
    (z u : Triangle) :
    rootTurn (replaceMarkedPoint q z) (replaceForestPoint d u) = rootTurn q d := rfl

theorem base_point_independent (q : MarkedCode) (d : FiniteForestSeed) (z u : Triangle) :
    FiniteMarkedForestBaseRepresents (replaceMarkedPoint q z) (replaceForestPoint d u) ↔
      FiniteMarkedForestBaseRepresents q d := Iff.rfl

/-- Every actual base witness extends to the full point relation after
ONE independent point z is recorded on the source and its forced literal
triangleCycle rotation is recorded on the target. All other data are kept. -/
theorem actual_full_point_representation_of_base (q : MarkedCode) (d : FiniteForestSeed)
    (hb : FiniteMarkedForestBaseRepresents q d) (z : Triangle) :
    FiniteMarkedForestRepresents (replaceMarkedPoint q z)
      (replaceForestPoint d (triangleCycle^[(rootTurn q d).val] z)) := by
  rcases hb with ⟨hc,hn,e,r,gauge,hg,hL,hP,hLambda,hV,hCorner⟩
  refine ⟨hc,hn,e,r,gauge,hg,hL,hP,hLambda,hV,hCorner,?_⟩
  change triangleCycle^[((r (finiteMarkedVertex q)).val)] z =
    triangleCycle^[(rootTurn q d).val] z
  exact congrArg (fun i : Fin 3 => triangleCycle^[i.val] z)
    (actual_rotation_forced_by_ports _ _ _ hCorner)

end WP.V5.Brownian.BC.AreaPointAugmentation
