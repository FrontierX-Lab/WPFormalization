import Papers.WP.Proof.Local.TwoCarrierIncidentCutoff.NativeZero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.ActualPairCutoff
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.FinitePrimitive
open WP.V5.Local.WordClusters WP.V5.Local.FilledComponent
open WP.V5.CarrierCut WP.V5.PreassignedCut WP.V5.SupportCreator
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (l:SL2Lift (sourceDeck B.surface))
local instance pairZeroLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance pairZeroLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {r n:ℕ}(kappa:Fin r→Classes.Primitive l.group)(hi:Function.Injective kappa)
 (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
   (Ico 0 (Classes.length l.group (kappa i))))
 (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
 (beta:Fin n≃ParabolicCuspClass l.group)

open WP.V5.ActualCutFibre WP.V5.ActualSignedFibre WP.V5.CutSupport WP.V5.ActualSupportFunctor

/-- The original two actual NN fibres have zero product whenever one
actual cut edge is too long. The covering condition permits loops and
shared seams and is checked on the SAME true physical cut. -/
theorem actual_covered_pair_NN_product_zero
    (c0 c1:Fin (cutData B hc l kappa hi hs hd beta).components)
    (hCover:∀e:Fin r,∃b:Fin 2,
      (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c0 ∨
      (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c1)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (hBad:∃e:Fin r,
      max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) (4*S*(2*(k:ℝ)+(2*(k:ℝ))^2))<
        B.curves.length (sourceCurve B hc l kappa e))
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
    actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c0)*
      actualFibre S k q (actualComponentCoreGroup B hc h l kappa hi hs hd beta c1)=0:=by
  obtain ⟨e,he⟩:=hBad
  obtain ⟨b,hb|hb⟩:=hCover e
  · have hz:=actual_incident_component_NN_zero B hc h l kappa hi hs hd beta c0
      R hR j e ⟨b,hb⟩ (lt_of_le_of_lt (le_max_left _ _) he) f hf
    rw [hz,zero_mul]
  · have hz:=actual_incident_component_NN_zero B hc h l kappa hi hs hd beta c1
      S hS k e ⟨b,hb⟩ (lt_of_le_of_lt (le_max_right _ _) he) q hq
    rw [hz,mul_zero]

/-- The signed two-fibre product likewise vanishes before integration;
the vanishing component has identically zero actual frame integrand. -/
theorem actual_covered_pair_signed_product_zero
    (c0 c1:Fin (cutData B hc l kappa hi hs hd beta).components)
    (hCover:∀e:Fin r,∃b:Fin 2,
      (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c0 ∨
      (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c1)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (hBad:∃e:Fin r,
      max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) (4*S*(2*(k:ℝ)+(2*(k:ℝ))^2))<
        B.curves.length (sourceCurve B hc l kappa e))
    (f:(Fin j→PSL2)→ℝ)(q:(Fin k→PSL2)→ℝ):
    signedFibre (actualComponentCoreGroup B hc h l kappa hi hs hd beta c0) R j f*
      signedFibre (actualComponentCoreGroup B hc h l kappa hi hs hd beta c1) S k q=0:=by
  obtain ⟨e,he⟩:=hBad
  obtain ⟨b,hb|hb⟩:=hCover e
  · have hz:=actual_incident_component_signed_zero B hc h l kappa hi hs hd beta c0
      R hR j e ⟨b,hb⟩ (lt_of_le_of_lt (le_max_left _ _) he) f
    rw [hz.2.2,zero_mul]
  · have hz:=actual_incident_component_signed_zero B hc h l kappa hi hs hd beta c1
      S hS k e ⟨b,hb⟩ (lt_of_le_of_lt (le_max_right _ _) he) q
    rw [hz.2.2,mul_zero]

end WP.V5.ActualPairCutoff
