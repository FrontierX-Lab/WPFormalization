import Papers.WP.Proof.Local.SignedWPIntegrability.WP

/-! A bounded Borel test is an ordinary test-function subtype. FibreFamily
is only a function type. No desired bound, descent, integral or source law
is stored in a structure field. The producer will prove those conclusions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.RawFibre
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor
open WP.V5.SignedWP

abbrev BorelWindowTest (R:ℝ)(j:ℕ) :=
  {f:WindowTuple R j→ℝ // Measurable f ∧ ∃C:ℝ,0≤C ∧ ∀a,|f a|≤C}

/-- The entire original fixed-length source family, with positive tuple
order explicit and no independently chosen value/data for a WP point. -/
abbrev FibreFamily {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P) :=
  ∀(g n:ℕ),WP.Stable g n→∀(L:Fin n→ℝ),
    (∀i,0≤L i)→∀(R:ℝ),0≤R→∀(j:ℕ),0<j→
      BorelWindowTest R j→G.Moduli g n L→ℝ

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- Generic uniqueness from the complete raw represented-group identity.
The final producer supplies both identities; neither is a source field. -/
theorem family_ext (F K:FibreFamily G)
    (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
      (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
      (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
      F g n st L hL R hR j hj f
        ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
        signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
          R j (extendWindowTest f.val))
    (hK:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
      (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
      (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
      K g n st L hL R hR j hj f
        ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
        signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
          R j (extendWindowTest f.val)) : F=K := by
  funext g n st L hL R hR j hj f Y
  let q:=((S.typeSource g n st).toOriginal L hL).symm Y
  obtain ⟨rho,hrho⟩:∃rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L,
      toModuli rho=q:=Quot.exists_rep q
  have hy:((S.typeSource g n st).toOriginal L hL) (toModuli rho)=Y:=by
    rw [hrho]
    exact ((S.typeSource g n st).toOriginal L hL).apply_symm_apply Y
  rw [←hy]
  exact (hF g n st L hL R hR j hj f rho).trans (hK g n st L hL R hR j hj f rho).symm

end WP.V5.RawFibre
