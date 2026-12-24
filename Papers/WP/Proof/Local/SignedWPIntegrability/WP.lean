import Papers.WP.Proof.Local.SignedWPIntegrability.Borel
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Actual SAME-G WP integrability for the original bounded-window signed
fibre. It uses the produced common native family bound and the existing
finite full-orbifold WP measure, never a default Bochner value. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w
namespace WP.V5.SignedWP
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.Local.TupleIntegral WP.V5.Local.WordLines
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.Stage1 WP.V5.Spectral

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource B g n hs)
  (D : ClassicalBorderedTypeSource S)

/-- No new WP measurability field: actual signed quotient descent composed
with the ORIGINAL whole measurable equivalence to SAME G. -/
theorem measurable_sameGSignedFibre (L : Fin n→ℝ) (hL : ∀ i, 0≤L i)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (f : WindowTuple R j→ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hfK : ∀ a, |f a|≤K) :
    Measurable (sameGSignedFibre S D L hL R j (extendWindowTest f)) :=
  (measurable_signedModuliFibre S L hL R hR j f hf K hK hfK).comp
    (D.toOriginal L hL).symm.measurable

/-- The common M_R is selected BEFORE every source/topology/physical vector,
WP point/order/window test. This is the original pointwise actual family bound,
transported to SAME G; no arbitrary other native surface is substituted. -/
theorem uniform_sameG_window_bound (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Ppsi : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} Ppsi)
      (H : HyperbolicCurveGeometry.{u,v,w} G) (A : AmbientRealization H)
      (hc : CompleteAmbient A) (B : SourceBundle A hc)
      (g n : ℕ) (hs : WP.Stable g n) (S : ClassicalWPTypeSource B g n hs)
      (D : ClassicalBorderedTypeSource S) (L : Fin n→ℝ) (hL : ∀ i, 0≤L i)
      (j : ℕ) (f : WindowTuple R j→ℝ), Measurable f →
      ∀ K : ℝ, 0≤K → (∀ a, |f a|≤K) → ∀ Y : G.Moduli g n L,
      |sameGSignedFibre S D L hL R j (extendWindowTest f) Y|≤
        (M : ℝ)^j*K*(2*Real.pi*(2*(g : ℝ)+(n : ℝ)-2)+
          (∑ i : Fin n,L i)*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩:=WP.V5.CalibratedFamily.uniform_actual_representation_family_bound R hR
  refine ⟨M,?_⟩
  intro Ppsi G H A hc B g n hs S D L hL j f hf K hK hfK Y
  change |signedModuliFibre S.referencePeripheral L R j (extendWindowTest f)
    ((D.toOriginal L hL).symm Y)|≤_
  generalize (D.toOriginal L hL).symm Y=X
  refine Quot.inductionOn X ?_
  intro rho
  exact hM Ppsi G H A hc B g n hs S L rho j f hf K hK hfK

/-- Genuine Bochner integrability under the original unnormalized fullG WP
measure, all fixed physical L and ALL j. Bound and measurability are proved,
not premises; the only test hypotheses are the source bounded Borel window. -/
theorem integrable_sameGSignedFibre (L : Fin n→ℝ) (hL : ∀ i, 0≤L i)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (f : WindowTuple R j→ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hfK : ∀ a, |f a|≤K) :
    Integrable (sameGSignedFibre S D L hL R j (extendWindowTest f)) (G.wpMeasure g n L) := by
  let : IsFiniteMeasure (G.wpMeasure g n L):=⟨lt_top_iff_ne_top.mpr (G.finite_volume g n L hs hL)⟩
  obtain ⟨M,hM⟩:=uniform_sameG_window_bound R hR
  exact Integrable.of_bound
    (measurable_sameGSignedFibre S D L hL R hR j f hf K hK hfK).aestronglyMeasurable
    ((M : ℝ)^j*K*(2*Real.pi*(2*(g : ℝ)+(n : ℝ)-2)+
      (∑ i : Fin n,L i)*Real.sinh (R/2)))
    (Filter.Eventually.of_forall (fun Y=>by
      simpa only [Real.norm_eq_abs] using hM Ppsi G H A hc B g n hs S D L hL j f hf K hK hfK Y))

/-- Actual source I_f^{h0,a,k}(x) has an INTEGRABLE signed tuple/frame
integrand, with precisely its old measure and boundary normalization. -/
theorem integrable_signedWPIntegral_integrand (W0 : ClassicalWPSource B)
    (Slices : ClassicalBorderedSlices W0)
    (h0 a k : ℕ) (hst : WP.Stable h0 (a+k)) (x : Fin k→ℝ) (hx : ∀ i, 0<x i)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (f : WindowTuple R j→ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hfK : ∀ t, |f t|≤K) :
    Integrable (sameGSignedFibre (W0.typeData h0 (a+k) hst) (Slices.typeSource h0 (a+k) hst)
      (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx) R j (extendWindowTest f))
      (G.wpMeasure h0 (a+k) (carrierBoundaryLengths a x)) :=
  integrable_sameGSignedFibre (W0.typeData h0 (a+k) hst) (Slices.typeSource h0 (a+k) hst)
    _ (carrier_lengths_nonnegative a x hx) R hR j f hf K hK hfK
end WP.V5.SignedWP
