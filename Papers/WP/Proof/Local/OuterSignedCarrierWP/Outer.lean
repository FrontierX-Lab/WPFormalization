import Papers.WP.Proof.Local.OuterSignedCarrierWP.SourceNN

/-! Actual WP measurability and finite absolute NN mass. The geometric
family used in the proof is genuinely produced before all tests; it is
not an explicit field or argument of these source-facing conclusions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OuterSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1.TrueCutRecording
open WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.CutRootWP WP.V5.NativeRootBudget
open WP.Geometry.HyperbolicCusps
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA}{g n:ℕ}(hg:WP.Stable g n)

/-- Finite WP absolute mass follows from the actual primitive cap and
Gauss--Bonnet, independently of any expected carrier count estimate. -/
theorem sourceNN_wp_finite (R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)
    (C:ℝ≥0∞)(hC:C≠⊤)(hf:∀a,f a≤C) :
    (∫⁻X,sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j f
      ∂G.wpMeasure g n (fun _=>0))≠⊤ := by
  obtain ⟨M,hM⟩:=sourceNN_uniform_bound R hR
  let K:ℝ≥0∞:=(M:ℝ≥0∞)^j*C*ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)))
  have hpt(X:G.Moduli g n (fun _=>0)):
      sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j f≤K:=by
    have ha:(A.model g n X).surface.area univ=
        ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))):=
      (SB.area_eq_source g n hg X).symm.trans (SB.actualArea g n hg X)
    simpa only [ha] using hM (A.model g n X) (hcA g n X) (SB.regularity g n hg X)
      (chosenSourceLift (A.model g n X).surface) j f C hf
  apply ne_top_of_le_ne_top _ (lintegral_mono hpt)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hC) ENNReal.ofReal_ne_top)
    (G.finite_volume g n (fun _=>0) hg (fun _=>le_rfl))

variable (T:MulticurveTopology.{u,v,w,z} G H)
  (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (hLabels:SourceLabelsAgree A hcA beta W0 hg)
  (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))

include T S hLabels h11 h20 in
/-- Positive-order source measurability uses the real finite geometric
cut family internally; no Borel selector or source-result premise is added. -/
theorem measurable_sourceNN (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) :
    Measurable (fun X:G.Moduli g n (fun _=>0)=>
      sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j f) := by
  have hm(r:ℕ):Measurable (actualOrderedRootSum (SB:=SB) A hcA beta hg
      (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) (r:=r) R j f):=by
    obtain ⟨_F,_hF,hLaw⟩:=actual_ordered_root_wp_integration A T hcA W0 S beta hg
      (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) hLabels h11 h20 (r:=r)
    exact (hLaw R hR j f hf).1
  have he:(fun X:G.Moduli g n (fun _=>0)=>
      sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j f)=
      fun X=>∑r∈Finset.range (rootCap R j+3),(r.factorial:ℝ≥0∞)⁻¹*
        actualOrderedRootSum (SB:=SB) A hcA beta hg
          (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) (r:=r) R j f X:=
    funext (sourceNN_eq_actual_cuts (SB:=SB) A hcA beta hg R hR j hj f hf)
  rw [he]
  exact Finset.measurable_sum _ (fun r _=>(hm r).const_mul _)

include T S hLabels h11 h20 in
theorem integrable_sourceNN_toReal (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(C:ℝ≥0∞)(hC:C≠⊤)(hfC:∀a,f a≤C) :
    Integrable (fun X:G.Moduli g n (fun _=>0)=>
      (sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j f).toReal)
        (G.wpMeasure g n (fun _=>0)) := by
  exact integrable_toReal_of_lintegral_ne_top
    (measurable_sourceNN (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj f hf).aemeasurable
    (sourceNN_wp_finite (SB:=SB) A hcA hg R hR j f C hC hfC)

end WP.V5.OuterSigned
