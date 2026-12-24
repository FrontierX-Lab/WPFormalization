import Papers.WP.Proof.Local.TwoCarrierTypedChild.Borel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedChild
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- The exact whole original PhysicalRelabel relation transports BOTH
component values with ONE isomorphism; the finite ordered root sum is thus
invariant, including all half-side flips and cusp labels. -/
theorem typedPairObservable_invariant (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    InvariantObservable W0 S0 D st (typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq):=by
  intro t u htu
  obtain ⟨_hx,a,ha⟩:=htu
  have hc (c : Fin D.components) (R0 : ℝ) (m : ℕ)
      (v : (Fin m→PSL2)→ℝ≥0∞) (hv : Measurable v) :
      componentFibre W0 S0 D st R0 m v hv c t=
        componentFibre W0 S0 D st R0 m v hv (a.vertexEquiv c) u:=by
    obtain ⟨rho,sigma,b,hrho,hsigma,hb,_hperipheral⟩:=ha c
    rw [componentFibre_of_representedBy W0 S0 D st R0 m v hv c t rho hrho,
      componentFibre_of_representedBy W0 S0 D st R0 m v hv (a.vertexEquiv c) u sigma hsigma]
    exact actualFibre_conjugacy R0 m v hv _ _ b hb
  have he (roots : Fin 2→Fin D.components) : Condition D M k1 k2 typeGenus typeCusps roots ↔
      Condition D M k1 k2 typeGenus typeCusps (fun i=>a.vertexEquiv (roots i)):=
    condition_isomorphism D D a roots M k1 k2 typeGenus typeCusps
  let e : (Fin 2→Fin D.components)≃(Fin 2→Fin D.components):=
    Equiv.piCongrRight (fun _=>a.vertexEquiv)
  unfold typedPairObservable
  apply Fintype.sum_equiv e
  intro roots
  change (if Condition D M k1 k2 typeGenus typeCusps roots then _ else 0)=
    if Condition D M k1 k2 typeGenus typeCusps (fun i=>a.vertexEquiv (roots i)) then _ else 0
  by_cases hroot : Condition D M k1 k2 typeGenus typeCusps roots
  · rw [ite_eq_left hroot,ite_eq_left ((he roots).mp hroot)]
    exact congrArg₂ (fun x y : ℝ≥0∞=>x*y) (hc (roots 0) R j f hf) (hc (roots 1) S k q hq)
  · rw [ite_eq_right hroot,ite_eq_right (fun hh=>hroot ((he roots).mpr hh))]

end WP.V5.Stage1.PairTypedChild
