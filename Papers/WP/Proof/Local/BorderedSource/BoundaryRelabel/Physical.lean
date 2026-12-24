import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.Actual
import Papers.WP.Proof.Local.RawRootedFibre.Integrals

/-! OWN source I_f relabelling on the literal cusp-first physical vector.
The approved normal map is geometry only. Both WP integrals and the exact
integer P normalization are consumed here on the already actual family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.BoundaryRelabelProposal.Actual
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.RawFibre WP.V5.Spectral

/-- Original cusp indices stay fixed; only the complete physical slots move. -/
def physicalBoundaryPerm (a:ℕ){k:ℕ}(sigma:Equiv.Perm (Fin k)) : Equiv.Perm (Fin (a+k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin a)) sigma).trans finSumFinEquiv)

theorem carrierBoundaryLengths_physical_perm (a:ℕ){k:ℕ}(x:Fin k→ℝ)(sigma:Equiv.Perm (Fin k)) :
    carrierBoundaryLengths a x∘physicalBoundaryPerm a sigma=carrierBoundaryLengths a (x∘sigma) := by
  funext i
  refine Fin.addCases (fun t=>?_) (fun t=>?_) i
  · simp [physicalBoundaryPerm,carrierBoundaryLengths]
  · simp [physicalBoundaryPerm,carrierBoundaryLengths]

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (F:FibreFamily G)
  (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f
      ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- Actual unnormalized signed source I_f is symmetric in its physical
boundary slots; original cusp labels are retained individually. -/
theorem sourceWPIntegral_physical_permutation (h a k:ℕ)(st:WP.Stable h (a+k))
    (x:Fin k→ℝ)(hx:∀i,0<x i)(sigma:Equiv.Perm (Fin k))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    sourceWPIntegral F h a k st x hx R hR j hj f=
      sourceWPIntegral F h a k st (x∘sigma) (fun i=>hx (sigma i)) R hR j hj f := by
  let L:=carrierBoundaryLengths a x
  let hL:∀i,0≤L i:=carrier_lengths_nonnegative a x hx
  let s:=physicalBoundaryPerm a sigma
  obtain ⟨_e,_hMP,he⟩:=actual_family_boundary_transport W0 S F hF h (a+k) st L hL s
  have hInt:=(he R hR j hj f).2
  have hvec:(⟨L∘s,(fun i=>hL (s i))⟩:{L:Fin (a+k)→ℝ //∀i,0≤L i})=
      ⟨carrierBoundaryLengths a (x∘sigma),carrier_lengths_nonnegative a (x∘sigma) (fun i=>hx (sigma i))⟩:=
    Subtype.ext (carrierBoundaryLengths_physical_perm a x sigma)
  have hv:=congrArg (fun p:{L:Fin (a+k)→ℝ //∀i,0≤L i}=>
    ∫Y,F h (a+k) st p.val p.property R hR j hj f Y ∂G.wpMeasure h (a+k) p.val) hvec
  exact hInt.trans hv

include hF in
/-- P=2*pi^2 and the full INTEGER exponent remain exactly the source
normalization under the proved physical boundary permutation. -/
theorem sourceNormalizedPlanarIntegral_physical_permutation (a k:ℕ)(st:WP.Stable 0 (a+k))
    (x:Fin k→ℝ)(hx:∀i,0<x i)(sigma:Equiv.Perm (Fin k))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    sourceNormalizedPlanarIntegral F a k st x hx R hR j hj f=
      sourceNormalizedPlanarIntegral F a k st (x∘sigma) (fun i=>hx (sigma i)) R hR j hj f := by
  unfold sourceNormalizedPlanarIntegral
  rw [sourceWPIntegral_physical_permutation W0 S F hF 0 a k st x hx sigma R hR j hj f]

end WP.V5.BoundaryRelabelProposal.Actual
