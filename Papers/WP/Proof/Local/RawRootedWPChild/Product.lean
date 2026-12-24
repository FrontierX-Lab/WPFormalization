import Papers.WP.Proof.Local.RawRootedFibre.Integrals
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual signed root WP integral times the OTHER full WP volumes.
Absolute integrability comes from the already produced actual fibre family,
not from a default Bochner value or a new product-factorization field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.RawChildProduct
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SignedWP
open WP.V5.RawFibre

/-- The finite-product marginal, including the actual masses of every
unobserved component. No normalization to independent probability laws. -/
theorem finite_product_integral_eval {ι:Type*}[Fintype ι][DecidableEq ι]
    {X:ι→Type*}[∀i,MeasurableSpace (X i)](mu:∀i,Measure (X i))
    [∀i,IsFiniteMeasure (mu i)](c:ι)(f:X c→ℝ)(hf:Integrable f (mu c)) :
    Integrable (fun Y:∀i,X i=>f (Y c)) (Measure.pi mu) ∧
      (∫Y:∀i,X i,f (Y c) ∂Measure.pi mu)=
        (∏i∈Finset.univ.erase c,(mu i univ).toReal)*(∫Y,f Y ∂mu c) := by
  have hfin:(∏i∈Finset.univ.erase c,mu i univ)≠⊤:=ENNReal.prod_ne_top (by finiteness)
  have hm:AEStronglyMeasurable f ((Measure.pi mu).map (Function.eval c)):=by
    rw [Measure.pi_map_eval]
    exact (hf.smul_measure hfin).aestronglyMeasurable
  refine ⟨integrable_comp_eval hf,?_⟩
  rw [←integral_map (measurable_pi_apply c).aemeasurable hm,Measure.pi_map_eval,
    integral_smul_measure]
  simp only [ENNReal.toReal_prod,smul_eq_mul]

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- ONE family is produced before every descriptor, physical vector,
component and test. Each signed root function is genuinely integrable on
the whole SAME-G child product, with every OTHER WP volume retained. -/
theorem exists_actual_family_child_product :
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f
          ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀(b:ℕ)(g n:Fin b→ℕ)(st:∀c,WP.Stable (g c) (n c))
        (L:∀c,Fin (n c)→ℝ)(hL:∀c i,0≤L c i)(c:Fin b)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j),
        Integrable (fun Y:∀i,G.Moduli (g i) (n i) (L i)=>
          F (g c) (n c) (st c) (L c) (hL c) R hR j hj f (Y c))
            (Measure.pi (fun i=>G.wpMeasure (g i) (n i) (L i))) ∧
        (∫Y:∀i,G.Moduli (g i) (n i) (L i),
          F (g c) (n c) (st c) (L c) (hL c) R hR j hj f (Y c)
            ∂Measure.pi (fun i=>G.wpMeasure (g i) (n i) (L i)))=
          (∏i∈Finset.univ.erase c,wpVolume G (g i) (n i) (L i))*
            (∫Y,F (g c) (n c) (st c) (L c) (hL c) R hR j hj f Y
              ∂G.wpMeasure (g c) (n c) (L c)) := by
  obtain ⟨F,hF,_hu⟩:=exists_unique_actual_fibre_family W0 S
  refine ⟨F,(fun g n st L hL R hR j hj f rho=>(hF.1 g n st L hL R hR j hj f rho).2.2),?_⟩
  intro b g n st L hL c R hR j hj f
  let inst(c:Fin b):IsFiniteMeasure (G.wpMeasure (g c) (n c) (L c)):=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume (g c) (n c) (L c) (st c) (hL c))⟩
  exact finite_product_integral_eval (fun i=>G.wpMeasure (g i) (n i) (L i)) c
    (F (g c) (n c) (st c) (L c) (hL c) R hR j hj f)
    (hF.2.1 (g c) (n c) (st c) (L c) (hL c) R hR j hj f).2

end WP.V5.RawChildProduct
