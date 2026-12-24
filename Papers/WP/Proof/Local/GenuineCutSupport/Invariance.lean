import Papers.WP.Proof.Local.GenuineCutSupport.RootCovariance
import Papers.WP.Proof.Local.GenuineCutSupport.Represented

/-! Full finite-ambiguity covariance of the ACTUAL tuple-fibre observable.
All legitimate roots are summed; arbitrary root selection is never licensed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators Classical
namespace WP.V5.CutSupport
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

theorem carrierObservable_invariant (M : ℕ) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    InvariantObservable W0 S D st (carrierObservable W0 S D st M R j f hf) := by
  intro t u htu
  obtain ⟨_hx,a,ha⟩:=htu
  have hc : ∀c, componentFibre W0 S D st R j f hf c t =
      componentFibre W0 S D st R j f hf (a.vertexEquiv c) u := by
    intro c
    obtain ⟨rho,sigma,q,hrho,hsigma,hq,_hperipheral⟩:=ha c
    rw [componentFibre_of_representedBy W0 S D st R j f hf c t rho hrho,
      componentFibre_of_representedBy W0 S D st R j f hf (a.vertexEquiv c) u sigma hsigma]
    exact actualFibre_conjugacy R j f hf _ _ q hq
  unfold carrierObservable
  exact Fintype.sum_equiv a.vertexEquiv _ _ (by
    intro c
    rw [←legitimateRoot_transport a M c]
    split_ifs <;> simp only [hc])

/-- In sufficiently large genus the invariant root sum equals the SAME
legitimate component fibre; the threshold follows from the actual root
complexity, independently of the number of original cusps. -/
theorem carrierObservable_eq_component (M g:ℕ) (hLarge:M+2<g)
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components) (c:Fin D.components)
    (hc:legitimateRoot D M c) (R:ℝ) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (t:CutModuli (W0:=W0) (D:=D) S st) :
    carrierObservable W0 S D st M R j f hf t=componentFibre W0 S D st R j f hf c t :=
  sum_legitimateRoot_eq M g hLarge hConnected hEuler c hc _

end WP.V5.CutSupport
