import Papers.WP.Proof.Local.GenuineCutSupport.Invariance
import Papers.WP.Proof.Local.GenuineCutSupport.Borel
import Papers.WP.Proof.Local.DisjointPairTemplate.SourceOrbit

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.OrderedPairCut
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- ALL original ordered distinct eligible roots, retaining every loop,
shared seam, individual genus/cusp cap and full edge cover. This is a literal
finite child-moduli observable, not an assumed invariant root selector. -/
def pairObservable (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q)
    (t : CutModuli (W0:=W0) (D:=D) S0 st) : ℝ≥0∞:=
  ∑roots : Fin 2→Fin D.components,if PairCutCover.Eligible D M roots then
    componentFibre W0 S0 D st R j f hf (roots 0) t*
      componentFibre W0 S0 D st S k q hq (roots 1) t else 0

/-- Actual separate component Borel producers give the joint two-child
observable's Borel property without an arbitrary measurable root choice. -/
theorem measurable_pairObservable (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    Measurable (pairObservable W0 S0 D st M R S j k f hf q hq):=by
  apply Finset.measurable_sum
  intro roots _hroots
  by_cases he : PairCutCover.Eligible D M roots
  · simp only [he,ite_true]
    exact (measurable_componentFibre W0 S0 D st R j f hf (roots 0)).mul
      (measurable_componentFibre W0 S0 D st S k q hq (roots 1))
  · simp only [he,ite_false]
    exact measurable_const

/-- The exact whole original PhysicalRelabel relation transports BOTH
component values with ONE isomorphism; the finite ordered root sum is thus
invariant, including all half-side flips and cusp labels. -/
theorem pairObservable_invariant (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    InvariantObservable W0 S0 D st (pairObservable W0 S0 D st M R S j k f hf q hq):=by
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
  have he (roots : Fin 2→Fin D.components) : PairCutCover.Eligible D M roots ↔
      PairCutCover.Eligible D M (fun i=>a.vertexEquiv (roots i)):=by
    constructor
    · exact DisjointTemplate.pair_eligible_transport a roots
    · intro h
      have hh:=DisjointTemplate.pair_eligible_transport a.symm (fun i=>a.vertexEquiv (roots i)) h
      change PairCutCover.Eligible D M (fun i=>a.vertexEquiv.symm (a.vertexEquiv (roots i))) at hh
      simpa only [Equiv.symm_apply_apply] using hh
  let e : (Fin 2→Fin D.components)≃(Fin 2→Fin D.components):=
    Equiv.piCongrRight (fun _=>a.vertexEquiv)
  unfold pairObservable
  apply Fintype.sum_equiv e
  intro roots
  change (if PairCutCover.Eligible D M roots then _ else 0)=
    if PairCutCover.Eligible D M (fun i=>a.vertexEquiv (roots i)) then _ else 0
  by_cases hroot : PairCutCover.Eligible D M roots
  · rw [ite_eq_left hroot,ite_eq_left ((he roots).mp hroot)]
    exact congrArg₂ (fun x y : ℝ≥0∞=>x*y) (hc (roots 0) R j f hf) (hc (roots 1) S k q hq)
  · rw [ite_eq_right hroot,ite_eq_right (fun hh=>hroot ((he roots).mpr hh))]

end WP.V5.Stage1.OrderedPairCut
