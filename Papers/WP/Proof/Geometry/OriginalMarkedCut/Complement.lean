import Papers.WP.Proof.Topology.ActualMarkedCutGraphConnected
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Region
import Papers.WP.Proof.Local.CoreSL.CoreBoundary

/-! Whole actual cut complements on the ORIGINAL source surface, not only
an arbitrary orbit descriptor or a set of numerical topology labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.OriginalMarkedCut
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable {k : ℕ} (κ : Fin k→Classes.Primitive l.group)
local notation "E" => CoherentLift.sourceIsometry B.surface hc l
local notation "e" => CoherentLift.primitiveEquiv B.surface hc B.curves l

def sourceCurve (i : Fin k) : B.curves.Primitive := (e).symm (κ i)
def sourceComplement : Set B.surface.Point := {p | ∀i,p∉B.curves.trace (sourceCurve B hc l κ i)}

theorem sourceCurve_trace (i : Fin k) :
    (E) '' Classes.trace l.group (κ i)=B.curves.trace (sourceCurve B hc l κ i) := by
  have h := CoherentLift.primitiveEquiv_trace B.surface hc B.curves l ((e).symm (κ i))
  simpa only [Equiv.apply_symm_apply,sourceCurve] using h

theorem complement_membership (p : OrbitSurface l.group) :
    (E) p∈sourceComplement B hc l κ ↔
      p∈FiniteCut.GlobalFactory.complement l.group (FiniteCut.MarkedCut.orderedCut l.group κ) := by
  have hmem (i : Fin k) : (E) p∈B.curves.trace (sourceCurve B hc l κ i) ↔
      p∈Classes.trace l.group (κ i) := by
    rw [←sourceCurve_trace]
    exact (E).injective.mem_set_image
  change (∀i,(E) p∉B.curves.trace (sourceCurve B hc l κ i)) ↔
    ¬∃c∈FiniteCut.MarkedCut.orderedCut l.group κ,p∈Classes.trace l.group c
  simp only [hmem,FiniteCut.MarkedCut.orderedCut,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro h hb
    obtain ⟨c,⟨i,hi⟩,hp⟩ := hb
    exact h i (hi.symm ▸ hp)
  · intro h i hp
    exact h ⟨κ i,⟨i,rfl⟩,hp⟩

/-- The entire original physical complement, with its inherited topology. -/
def complementHomeomorph :
    FiniteCut.GlobalFactory.complement l.group (FiniteCut.MarkedCut.orderedCut l.group κ) ≃ₜ
      sourceComplement B hc l κ :=
  (E).toHomeomorph.subtype (fun p => (complement_membership B hc l κ p).symm)

def componentEquiv :
    FiniteCut.GlobalFactory.Components l.group (FiniteCut.MarkedCut.orderedCut l.group κ) ≃
      ConnectedComponents (sourceComplement B hc l κ) :=
  CoreSL.componentEquiv (complementHomeomorph B hc l κ)

@[simp] theorem componentEquiv_mk (p : FiniteCut.GlobalFactory.complement l.group
    (FiniteCut.MarkedCut.orderedCut l.group κ)) :
    componentEquiv B hc l κ (ConnectedComponents.mk p)=
      ConnectedComponents.mk (complementHomeomorph B hc l κ p) := rfl

end WP.V5.Stage1.OriginalMarkedCut
