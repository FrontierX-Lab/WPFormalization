import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Definitions
import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! TYPE-only narrower classical-scope candidate. No theorem, sorry,
inhabitant or consumer of this target is supplied. It does not extend the
old intrinsic-fibre leaf without independent Root approval. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
universe u v w
namespace WP.V5.Stage1.NonsimpleFunctional
open WP WP.External WP.V5.Spectral WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Set MeasureTheory

/-- Ordinary actual intrinsic WP regularity and Huang(3.25), using the SAME
source-identified M only. N is the EXISTING physical core/all-boundary normal
specification, not a new estimate or WP-law field. No ambient orbital identity,
Ω result, λ continuity or paper normalized-carrier recording appears. -/
def ClassicalIntrinsicFibreTarget
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : AmbientRealization H} {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
    (W0 : ClassicalWPSource B0) (Slices : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G)
    (_N : NativeBorderedFamilySource Slices M) : Prop :=
  ∃ K : ℝ,1≤K ∧ ∀(h a k : ℕ)(hs : Stable h (a+k)),1≤k →
    ∀(f : ℝ→ℝ)(T B : ℝ),HuangTest f T B →
      Measurable (fun x : Fin k→ℝ => huangCarrierFibre G M h a k hs x f T) ∧
      ∀(x : Fin k→ℝ)(hx : ∀i,0<x i),
        Integrable (fun X => huangFillingOrbital (M.realize h a k hs x hx X) f T)
          (G.wpMeasure h (a+k) (carrierBoundaryLengths a x)) ∧
        |huangCarrierFibre G M h a k hs x f T|≤
          K*(carrierComplexity h a k : ℝ)*(1+T)*Real.exp T*B ∧
        (2*T<∑i,x i → huangCarrierFibre G M h a k hs x f T=0) ∧
        (2*T/Real.pi<(carrierComplexity h a k : ℝ) → huangCarrierFibre G M h a k hs x f T=0)

end WP.V5.Stage1.NonsimpleFunctional
