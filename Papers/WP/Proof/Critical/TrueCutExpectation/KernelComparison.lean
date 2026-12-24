import Papers.WP.Proof.Critical.TrueCutExpectation.PoolExpansion
import Papers.WP.Proof.Critical.CutBoxIntegral

/-! The true and old numerical families have the SAME length kernel.
This proves equality of integrals, never equality of their tuple labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped Classical UpperHalfPlane MatrixGroups BigOperators ENNReal
namespace WP.V5.Stage1.TrueCutExpectation
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.Critical WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource TrueCutRecording

/-- Zero physical edge length kills the Jacobian POINTWISE, so the strict
positive box equals the old nonnegative-cone/cutLengthTest integral even
without assumptions on the nonnegative Borel component weight. -/
theorem positive_box_kernel_eq (r : ℕ) (W : ℝ) (V : (Fin r→ℝ)→ℝ≥0∞) :
    (∫⁻x in {x : Fin r→ℝ | ∀e,0<x e ∧ x e≤W},V x*∏e,ENNReal.ofReal (x e))=
      ∫⁻x in {x : Fin r→ℝ | ∀e,0≤x e},
        cutLengthTest r W x*V x*∏e,ENNReal.ofReal (x e) := by
  have h0 (e : Fin r) : MeasurableSet {x : Fin r→ℝ | 0<x e} :=
    (isOpen_lt continuous_const (continuous_apply e)).measurableSet
  have hW (e : Fin r) : MeasurableSet {x : Fin r→ℝ | x e≤W} :=
    (isClosed_le (continuous_apply e) continuous_const).measurableSet
  have hN (e : Fin r) : MeasurableSet {x : Fin r→ℝ | 0≤x e} :=
    (isClosed_le continuous_const (continuous_apply e)).measurableSet
  have hm : MeasurableSet {x : Fin r→ℝ | ∀e,0<x e ∧ x e≤W} := by
    convert (MeasurableSet.iInter fun e=>(h0 e).inter (hW e)) using 1
    ext x
    simp
  have hn : MeasurableSet {x : Fin r→ℝ | ∀e,0≤x e} := by
    convert (MeasurableSet.iInter hN) using 1
    ext x
    simp
  rw [←lintegral_indicator hm,←lintegral_indicator hn]
  apply lintegral_congr
  intro x
  by_cases hp : ∀e,0<x e ∧ x e≤W
  · have hx : x∈cutLengthBox r W:=⟨fun e=>(hp e).1.le,fun e=>(hp e).2⟩
    have hp' : x∈{x : Fin r→ℝ | ∀e,0<x e ∧ x e≤W}:=hp
    have hn' : x∈{x : Fin r→ℝ | ∀e,0≤x e}:=fun e=>(hp e).1.le
    simp only [indicator_of_mem hp',indicator_of_mem hn',
      cutLengthTest,indicator_of_mem hx,one_mul]
  · have hp' : x∉{x : Fin r→ℝ | ∀e,0<x e ∧ x e≤W}:=hp
    rw [indicator_of_notMem hp']
    by_cases hn0 : ∀e,0≤x e
    · have hn' : x∈{x : Fin r→ℝ | ∀e,0≤x e}:=hn0
      rw [indicator_of_mem hn']
      by_cases hb : x∈cutLengthBox r W
      · have hz : ∃e,x e≤0 := by
          by_contra! h
          exact hp (fun e=>⟨h e,hb.2 e⟩)
        obtain ⟨e,he⟩:=hz
        have hprod : (∏i : Fin r,ENNReal.ofReal (x i))=0 :=
          Finset.prod_eq_zero (Finset.mem_univ e) (ENNReal.ofReal_eq_zero.mpr he)
        simp only [hprod,mul_zero]
      · simp only [cutLengthTest,indicator_of_notMem hb,zero_mul]
    · have hn' : x∉{x : Fin r→ℝ | ∀e,0≤x e}:=hn0
      rw [indicator_of_notMem hn']

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A) {g n : ℕ}
local notation "B" X:max => A.model g n X
local notation "l" X:max => CoherentLift.chosenSourceLift (BorderedGeometry.surface (B X))
local instance (X : G.Moduli g n (fun _=>0)) : DiscreteTopology (l X).group :=
  CoherentLift.source_lift_discrete (B X).surface (l X)
local instance (X : G.Moduli g n (fun _=>0)) : IsCancelSMul (l X).group ℍ :=
  CoherentLift.source_lift_free (B X).surface (l X)

/-- CONDITIONAL on the generic classical target until its isolated source
is installed. No own statistic or asymptotic bound is an input. -/
theorem true_shape_integral_eq_old
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (l X).group)
    {S : SourceBundle A hcA} (W0 : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W0)
    (hg : WP.Stable g n) (Law : GenuineLengthCutIntegrationTarget A hcA β W0 Slices hg)
    (hlabels : SourceLabelsAgree A hcA β W0 hg) (hex1 : (g,n)≠(1,1)) (hex2 : (g,n)≠(2,0))
    (MI : MirzakhaniIntegration G H T) {r : ℕ} (o : T.Orbit g n r) (W : ℝ) :
    Measurable (trueShapeLengthSum A hcA β (T.cut o) W (fun _=>1)) ∧
    (∫⁻X,trueShapeLengthSum A hcA β (T.cut o) W (fun _=>1) X ∂G.wpMeasure g n (fun _=>0))=
      ∫⁻X,T.orbitSum o (cutLengthTest r W) X ∂G.wpMeasure g n (fun _=>0) := by
  have h:=Law hlabels hex1 hex2 r (T.cut o) (T.cut_stable o) (T.cut_connected o)
    (T.cut_euler o) W (fun _=>1) measurable_const
  refine ⟨h.1,?_⟩
  rw [h.2,MI.orbit_integral o hg hex1 hex2 (cutLengthTest r W) (cutLengthTest_measurable r W)]
  congr 1
  simpa only [one_mul] using positive_box_kernel_eq r W (fun x=>ENNReal.ofReal ((T.cut o).volumeProduct G x))

end WP.V5.Stage1.TrueCutExpectation
