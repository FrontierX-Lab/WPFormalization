import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyUniformMarkSaturation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourChainBorel

/-! The limit domination and the two actual rerooting laws give equality
with the original Brownian chain kernel on the common probability space. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped unitInterval ENNReal

namespace WP.V5.Brownian.BC

open WP.V5.Brownian.TangentCoding

/-- The original continuous candidate for the finite proxy limit, with
the same scaled labels and the same lifetime-tree identifications. -/
def originalOrdinaryChainKernel (E Z : C(ℝ,ℝ)) : C(I×I,ℝ) := by
  letI : MetricSpace (FiniteCodeSpace 1 E Z) :=
    instMetricSpaceCodeQuotient (finiteTreeSame 1 E) (finiteCost 1 Z)
      (fun _ _ => ENNReal.ofReal_ne_top)
  exact ⟨fun x => (1/2:ℝ)*dist (finiteCodeProjection 1 E Z x.1) (finiteCodeProjection 1 E Z x.2),
    continuous_const.mul
      (((continuous_finiteCodeProjection 1 E Z Z.continuous).comp continuous_fst).dist
       ((continuous_finiteCodeProjection 1 E Z Z.continuous).comp continuous_snd))⟩

theorem originalOrdinaryChainKernel_apply (E Z : C(ℝ,ℝ)) (s t : I) :
    originalOrdinaryChainKernel E Z (s,t) =
      (1/2:ℝ)*(chainEDistance (finiteTreeSame 1 E) (finiteCost 1 Z) s t).toReal := rfl

theorem measurable_originalOrdinaryChainKernel_eval :
    Measurable (fun p : (C(ℝ,ℝ)×C(ℝ,ℝ))×(I×I) => originalOrdinaryChainKernel p.1.1 p.1.2 p.2) := by
  have h := ENNReal.measurable_toReal.comp (measurable_marked_contour_chainEDistance 1)
  exact measurable_const.mul h

attribute [local irreducible] originalOrdinaryChainKernel

/-- The two uniform-mark rerooting identities and matching rooted
distances give equality of two dominated continuous kernels. -/
theorem ae_original_ordinary_proxy_eq_chain_of_reroot_laws
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D B : Ω → C(I×I,ℝ)) (m : Ω → I) (hm : Measurable m)
    (hD : Measurable (fun x : Ω×(I×I) => D x.1 x.2))
    (hB : Measurable (fun x : Ω×(I×I) => B x.1 x.2))
    (hNonneg : ∀ᵐ w ∂P, ∀ s t : I, 0 ≤ D w (s,t))
    (hDom : ∀ᵐ w ∂P, ∀ s t : I, D w (s,t) ≤ B w (s,t))
    (hRoot : ∀ᵐ w ∂P, ∀ s : I, D w (m w,s) = B w (m w,s))
    (hProxyReroot : IdentDistrib (fun x : Ω×(I×I) => D x.1 x.2)
      (fun x : Ω×(I×I) => D x.1 (m x.1,x.2.1)) (P.prod volume) (P.prod volume))
    (hSphereReroot : IdentDistrib (fun x : Ω×(I×I) => B x.1 x.2)
      (fun x : Ω×(I×I) => B x.1 (m x.1,x.2.1)) (P.prod volume) (P.prod volume)) :
    ∀ᵐ w ∂P, D w = B w := by
  let Q := P.prod (volume : Measure (I×I))
  let r (x : Ω×(I×I)) := (x.1,(m x.1,x.2.1))
  have hr : Measurable r := measurable_fst.prodMk
    ((hm.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hDr : Measurable (fun x : Ω×(I×I) => D x.1 (m x.1,x.2.1)) := hD.comp hr
  have hBr : Measurable (fun x : Ω×(I×I) => B x.1 (m x.1,x.2.1)) := hB.comp hr
  have hSame : ∀ᵐ x ∂Q, D x.1 (m x.1,x.2.1) = B x.1 (m x.1,x.2.1) :=
    (ae_prod_iff_ae_ae (measurableSet_eq_fun hDr hBr)).mpr
      (hRoot.mono fun _ h => Eventually.of_forall fun x => h x.1)
  have hRootLaw : IdentDistrib (fun x : Ω×(I×I) => D x.1 (m x.1,x.2.1))
      (fun x => B x.1 (m x.1,x.2.1)) Q Q :=
    IdentDistrib.of_ae_eq hDr.aemeasurable hSame
  exact ae_original_ordinary_proxy_eq_of_uniform_mark_law P D B hD hB hNonneg hDom
    (hProxyReroot.trans (hRootLaw.trans hSphereReroot.symm))

end WP.V5.Brownian.BC
