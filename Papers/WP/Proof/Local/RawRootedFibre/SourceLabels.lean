import Papers.WP.Proof.Local.RawRootedFibre.Producer
import Papers.WP.Proof.Local.RawRootedFibre.CuspClasses
import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift

/-! Original Source9 cusp labels induce the actual coherent-SL cusp catalogue.
This is pointwise; no measurable choice of labels or new ordinary input is claimed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.RawFibre
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicCusps
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)

/-- The same original cusp index, not an arbitrary permutation with the same cardinality. -/
def sourceCuspEquiv (g n:ℕ)(st:WP.Stable g n)(X:G.Moduli g n (fun _=>0)) :
    Fin n≃ParabolicCuspClass (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface).group :=
  Cusps.peripheralCuspEquiv (SB.group g n st X)
    (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
    ((W0.typeData g n st).sourceCusps X).peripheral

/-- The original cusp labelling, using the coherent lift certificate
already carried by the same WP source. -/
def sourceCuspEquivAtWPLift (g n : ℕ) (st : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    Fin n ≃ ParabolicCuspClass (WP.V5.Stage1.CoherentLift.chosenWPLift W0 g n st X).group :=
  Cusps.peripheralCuspEquiv (SB.group g n st X)
    (WP.V5.Stage1.CoherentLift.chosenWPLift W0 g n st X)
    ((W0.typeData g n st).sourceCusps X).peripheral

/-- Both lifts choose from the same exact existence proposition. The
resulting cusp equivalence is literally the one used by the catalogue. -/
theorem sourceCuspEquivAtWPLift_eq (g n : ℕ) (st : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    sourceCuspEquivAtWPLift W0 g n st X = sourceCuspEquiv W0 g n st X := rfl

/-- Exact source-label agreement INSIDE the original ambient PSL subgroup,
including conjugacy and inversion of the primitive generator. -/
theorem sourceCuspEquiv_labels (g n:ℕ)(st:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(i:Fin n) :
    ∃q:sourceDeck (A.model g n X).surface,
      let l:=WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface
      let a:PSL2:=(l.equivalence (cuspClassPrimitive l.group (sourceCuspEquiv W0 g n st X i)).val).val
      let b:PSL2:=((W0.typeData g n st).sourceCusps X).peripheral.generator i
      a=q.val*b*q.val⁻¹ ∨ a=q.val*b⁻¹*q.val⁻¹ := by
  obtain ⟨q,hq⟩:=Cusps.peripheralCuspEquiv_representative (SB.group g n st X)
    (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
    ((W0.typeData g n st).sourceCusps X).peripheral i
  refine ⟨q,?_⟩
  rcases hq with hq|hq
  · left
    exact congrArg (fun p:Deck (SB.group g n st X)=>(p:PSL2)) hq
  · right
    exact congrArg (fun p:Deck (SB.group g n st X)=>(p:PSL2)) hq

end WP.V5.RawFibre
