import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.Complete
import Papers.WP.Proof.Geometry.SimpleSmallWaist.OriginalPositiveDensityTail
import Papers.WP.Proof.Spectral.Huang.AllGenusCuspCompletion.Orbital
import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Complete
import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Literal
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.MixedMoment
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Signed
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.PhysicalCut
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Full
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryFamily
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Moments, short-waist removal and orbital limits for the same canonical WP surfaces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "M₀" => markedBoundaryFamily J₀
local notation "D₀" => (exists_native_bordered_family J₀).choose_spec.some
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀


namespace WP.V5.Stage1.SimpleTruncatedMoments

open scoped BigOperators _root_.Topology
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry
open WP.V5.Local.Joint

theorem wp_positive_simple_truncated_moments :
    ∀ (gs ns : ℕ→ℕ) (_hg : Tendsto gs atTop atTop)
    (lam : ℝ) (_hlam : 0<lam)
    (_hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (_hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (_hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (_hd : 0<d),
    (∀ᶠj in atTop,
      MemLp (fun X : (G₀).Moduli (gs j) (ns j) (fun _ => 0) => normalizedStatistic (H₀) W d Tmax
        X)
        2 (wpProbability (G₀) (gs j) (ns j))) ∧
    Tendsto (fun j => ∫X : (G₀).Moduli (gs j) (ns j) (fun _ => 0),
      normalizedStatistic (H₀) W d Tmax X ∂wpProbability (G₀) (gs j) (ns j)) atTop
      (𝓝 (limitMean jointTheory (G₀) lam W d Tmax)) ∧
    Tendsto (fun j => ∫X : (G₀).Moduli (gs j) (ns j) (fun _ => 0),
      (normalizedStatistic (H₀) W d Tmax X)^2 ∂wpProbability (G₀) (gs j) (ns j)) atTop
      (𝓝 ((limitMean jointTheory (G₀) lam W d Tmax)^2)) ∧
    Tendsto (fun j => ProbabilityTheory.variance
      (fun X : (G₀).Moduli (gs j) (ns j) (fun _ => 0) => statistic (H₀) W d Tmax X)
        (wpProbability (G₀) (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫X : (G₀).Moduli (gs j) (ns j) (fun _ => 0),
      (normalizedStatistic (H₀) W d Tmax X-limitMean jointTheory (G₀) lam W d Tmax)^2
        ∂wpProbability (G₀) (gs j) (ns j)) atTop (𝓝 0) :=
  positive_simple_truncated_moments H₀ T₀ A₀ AC₀ B₀ μ₀

end WP.V5.Stage1.SimpleTruncatedMoments

namespace WP.V5.Stage1.SmallWaist

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral Set Filter MeasureTheory

set_option maxHeartbeats 3000000 in
-- Unify the canonical geometry and its dependent family projections.
theorem wp_original_positive_density_short_waist_removal :
    ∀ (f : ℝ → ℝ) (T K : ℝ) (_hTest : HuangTest f T K)
    (_hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (a b : ℝ) (_ha : 0 < a),
    ∃ C : ℝ, 0 < C ∧ ∃ G0 : ℕ, 1 ≤ G0 ∧
      (∀ g n : ℕ, G0 ≤ g → (n : ℝ)/(g : ℝ) ∈ Icc a b →
        (Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
            huangPrimitiveOrbital (H₀) X f T / (g : ℝ)) (wpProbability (G₀) g n) ∧
          (∫ X : (G₀).Moduli g n (fun _ => 0),
            |huangPrimitiveOrbital (H₀) X f T / (g : ℝ)| ∂wpProbability (G₀) g n) ≤ C) ∧
        ∀ d ∈ Icc (0 : ℝ) 1,
          Integrable (fun X : (G₀).Moduli g n (fun _ => 0) => smallStatistic (H₀) f d X)
            (wpProbability (G₀) g n) ∧
          (∫ X : (G₀).Moduli g n (fun _ => 0), smallStatistic (H₀) f d X ∂wpProbability (G₀) g
            n) /
            (g : ℝ) ≤ C * d^2 * (1 + |Real.log d|)) ∧
      ∀ lam ∈ Icc a b, ∀ d ∈ Icc (0 : ℝ) 1,
        IntegrableOn (limitIntegrand jointTheory (G₀) lam f) (Icc 0 d) ∧
        (∫ x in Icc 0 d, |limitIntegrand jointTheory (G₀) lam f x|) ≤ C * d^2 * (1 + |Real.log
          d|) :=
  original_positive_density_short_waist_removal T₀ μ₀ A₀ AC₀ B₀ W₀ J₀ M₀ D₀

end WP.V5.Stage1.SmallWaist

namespace WP.V5.CuspComplete

open Set Filter MeasureTheory
open scoped _root_.Topology
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.Stage1.SmallWaist WP.V5.Stage1.OrbitalEndpoint WP.V5.OrbitalPartition
open WP.V5.ActualOrbitalSplit

theorem wp_original_full_orbital_cusp_dominated_l1 :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (_hr : Tendsto (fun m => (gs m : ℝ) / (ns m : ℝ)) atTop (𝓝 0))
    (f : ℝ → ℝ) (T B : ℝ) (_hf : HuangTest f T B),
    (∀ᶠ m in atTop, Integrable (fun X : (G₀).Moduli (gs m) (ns m) (fun _ => 0) =>
      huangPrimitiveOrbital (H₀) X f T / (ns m : ℝ)) (wpProbability (G₀) (gs m) (ns m))) ∧
    Tendsto (fun m => ∫X : (G₀).Moduli (gs m) (ns m) (fun _ => 0),
      |huangPrimitiveOrbital (H₀) X f T / (ns m : ℝ) - criticalOrbitalFunctional (M₀) f T|
        ∂wpProbability (G₀) (gs m) (ns m)) atTop (𝓝 0) :=
  original_full_orbital_cusp_dominated_l1 H₀ T₀ μ₀ A₀ AC₀ B₀ W₀ J₀ M₀ D₀

end WP.V5.CuspComplete

namespace WP.V5.Stage1.PositiveFunctional

open scoped BigOperators _root_.Topology
open WP WP.External WP.V5.Spectral Set MeasureTheory

set_option maxHeartbeats 3000000 in
-- Unify the canonical geometry and its dependent family projections.
theorem wp_positive_orbital_functional_smooth_source :
    ∀ (f : ℝ→ℝ) (_hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (_hcompact : HasCompactSupport f) (_heven : Function.Even f),
    ∃T B : ℝ,0<T ∧ 0<B ∧ HuangTest f T B ∧
      (∀lam : ℝ,0<lam → IntegrableOn (SimpleFunctional.sourceIntegrand jointTheory (G₀) lam f)
        (Ioi (0 : ℝ))) ∧
      (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k → ∀(L : Fin k→ℝ)(hL : ∀i,0<L i),
        Integrable (fun X=>huangFillingOrbital ((M₀).realize 0 a k hs L hL X) f T)
          ((G₀).wpMeasure 0 (a+k) (carrierBoundaryLengths a L))) ∧
      (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k →
        Measurable (fun L : Fin k→ℝ=>NonsimpleFunctional.rawFibre (M₀) a k hs L f T)) ∧
      (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k → ∀lam : ℝ,0<lam →
        Integrable (fun L : Fin k→ℝ=>NonsimpleFunctional.normalizedFibre (M₀) a k hs L f T*
          NonsimpleFunctional.capWeight jointTheory (G₀) lam L) volume) ∧
      (∃s : Finset (ℕ×ℕ),∀lam : ℝ,0<lam →
        ∀q∉s,NonsimpleFunctional.typeContribution (M₀) q lam f T=0) ∧
      (∀lam : ℝ,0<lam → HasSum
        (fun q : ℕ×ℕ=>NonsimpleFunctional.typeContribution (M₀) q lam f T)
        (NonsimpleFunctional.nonsimpleFunctional (M₀) lam f T)) ∧
      ContinuousOn (fun lam : ℝ=>orbitalFunctional (M₀) lam f T) (Ioi (0 : ℝ)) ∧
      (∀a b : ℝ,0<a → UniformContinuousOn
        (fun lam : ℝ=>orbitalFunctional (M₀) lam f T) (Icc a b)) :=
  positive_orbital_functional_smooth_source M₀ W₀ J₀ D₀

end WP.V5.Stage1.PositiveFunctional

namespace WP.V5.Stage1.PositiveFunctional

open scoped BigOperators
open WP WP.External WP.V5.Spectral Set MeasureTheory
open WP.Task2.CoefficientsWindows

set_option maxHeartbeats 3000000 in
-- Unify the canonical geometry and its dependent family projections.
theorem wp_orbitalFunctional_eq_source :
    ∀ (lam : ℝ) (f : ℝ→ℝ) (T : ℝ),
    orbitalFunctional (M₀) lam f T =
      lam/((2*Real.pi^2)*XR (densityY lam))*
        (∫L in Ioi (0 : ℝ),SimpleFunctional.sourceIntegrand jointTheory (G₀) lam f L) +
      ∑'q : ℕ×ℕ,if hs : Stable 0 (q.1+q.2) ∧ 1≤q.2 then
        (lam*(XR (densityY lam))^((q.1 : ℤ)-1)/
          ((q.1.factorial : ℝ)*(q.2.factorial : ℝ)*(2*Real.pi^2)^q.2))*
          ∫L : Fin q.2→ℝ in {L | ∀i,0<L i},
            NonsimpleFunctional.normalizedFibre (M₀) q.1 q.2 hs.1 L f T*
              ((∑j : Fin q.2,boundaryFactor (densityY lam) (L j)*
                ∏i∈Finset.univ.erase j,
                  (planarCapSeries jointTheory (G₀) (L i) (XR (densityY lam))).re)*∏i,L i)
      else 0 :=
  orbitalFunctional_eq_source M₀

end WP.V5.Stage1.PositiveFunctional

namespace WP.V5.Stage1.PositiveFunctional

open scoped BigOperators
open WP WP.External WP.V5.Spectral Set MeasureTheory
open WP.Task2.CoefficientsWindows

set_option maxHeartbeats 3000000 in
-- Unify the canonical geometry and its dependent family projections.
theorem wp_orbitalFunctional_cutoff_independent :
    ∀ (lam : ℝ) (f : ℝ→ℝ) (T U : ℝ)
    (_hfT : ∀t,T < |t| → f t=0) (_hfU : ∀t,U < |t| → f t=0),
    orbitalFunctional (M₀) lam f T=orbitalFunctional (M₀) lam f U :=
  orbitalFunctional_cutoff_independent M₀

end WP.V5.Stage1.PositiveFunctional

namespace WP.V5.NonsimpleL2

open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology
open WP WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.Stage1.NonsimpleFunctional

set_option maxHeartbeats 3000000 in
-- Unify the canonical geometry and its dependent family projections.
theorem wp_original_nonsimple_mixed_second_moment :
    ∀ (gs ns : ℕ → ℕ) (_hg : Tendsto gs atTop atTop) (lam : ℝ) (_hlam : 0 < lam)
    (_hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (R S B C : ℝ) (_hf : HuangTest f R B) (_hq : HuangTest q S C),
    (∀ᶠ m in atTop, Integrable (fun X =>
      nonsimpleOrbital ((A₀).model (gs m) (ns m) X) f R *
        nonsimpleOrbital ((A₀).model (gs m) (ns m) X) q S) (wpProbability (G₀) (gs m) (ns m))) ∧
    Tendsto (fun m =>
      (∫ X, nonsimpleOrbital ((A₀).model (gs m) (ns m) X) f R *
        nonsimpleOrbital ((A₀).model (gs m) (ns m) X) q S ∂wpProbability (G₀) (gs m) (ns m)) /
          (gs m : ℝ)^2) atTop
      (𝓝 (nonsimpleFunctional (M₀) lam f R * nonsimpleFunctional (M₀) lam q S)) :=
  original_nonsimple_mixed_second_moment A₀ (AC₀).complete_domain W₀ J₀ M₀ D₀ T₀

end WP.V5.NonsimpleL2

namespace WP.V5.NonsimpleL2

open Set Filter MeasureTheory
open scoped BigOperators ENNReal _root_.Topology
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.Stage1.NonsimpleFunctional WP.V5.HuangLinearity

set_option maxHeartbeats 3000000 in
-- Unify the canonical geometry and its dependent family projections.
theorem wp_original_nonsimple_signed_l2_data :
    ∀ (gs ns:ℕ→ℕ) (_hg :Tendsto gs atTop atTop) (lam:ℝ) (_hlam :0<lam)
    (_hd :Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (f:ℝ→ℝ) (T B:ℝ) (_hf :HuangTest f T B),
    Tendsto (fun m=>∫X,(nonsimpleOrbital ((A₀).model (gs m) (ns m) X) f T/(gs m:ℝ)-
      nonsimpleFunctional (M₀) lam f T)^2 ∂wpProbability (G₀) (gs m) (ns m)) atTop (𝓝 0) ∧
    ∀ᶠm in atTop,IsProbabilityMeasure (wpProbability (G₀) (gs m) (ns m)) ∧
      AEStronglyMeasurable (fun X=>nonsimpleOrbital ((A₀).model (gs m) (ns m) X) f T/(gs m:ℝ))
        (wpProbability (G₀) (gs m) (ns m)) ∧
      Integrable (fun X=>(nonsimpleOrbital ((A₀).model (gs m) (ns m) X) f T/(gs m:ℝ)-
        nonsimpleFunctional (M₀) lam f T)^2) (wpProbability (G₀) (gs m) (ns m)) :=
  original_nonsimple_signed_l2_data A₀ (AC₀).complete_domain W₀ J₀ M₀ D₀ T₀

end WP.V5.NonsimpleL2

namespace WP.V5.NonsimpleL2

open Set Filter MeasureTheory
open scoped BigOperators ENNReal _root_.Topology
open WP WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalS2 WP.V5.AHS2CurrentJoin
open WP.V5.AHPairWindows WP.V5.AHJointKernel WP.V5.NonsimpleFirstMean WP.V5.CoefficientsVolume
open WP.V5.OrbitalPartition WP.V5.NSSecond

set_option maxHeartbeats 3000000 in
-- Unify the canonical geometry and its dependent family projections.
theorem wp_original_nonsimple_centered_l2_from_physical_cut :
    ∀ (gs ns : ℕ→ℕ) (_hg : Tendsto gs atTop atTop) (lam : ℝ) (_hlam : 0<lam)
    (_hd : Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam))
    (f : ℝ→ℝ) (T B : ℝ) (_hf : HuangTest f T B) (_hpos : ∀s,0≤f s),
    Tendsto (fun i => ∫ X, (nonsimpleOrbital ((A₀).model (gs i) (ns i) X) f T/(gs i:ℝ)-
      nonsimpleFunctional (M₀) lam f T)^2 ∂wpProbability (G₀) (gs i) (ns i)) atTop (𝓝 0) :=
  original_nonsimple_centered_l2_from_physical_cut A₀ (AC₀).complete_domain W₀ J₀ M₀ D₀ T₀

end WP.V5.NonsimpleL2

namespace WP.V5.NonsimpleL2

open Set Filter MeasureTheory
open scoped BigOperators ENNReal _root_.Topology
open WP WP.External WP.External.ShortFillingGeometry WP.External.HyperbolicPacking
open WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.Stage1.NonsimpleFunctional WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.PositiveFunctional WP.V5.ActualOrbitalSplit WP.Task2.CoefficientsWindows

theorem wp_original_full_orbital_l1 :
    ∀ (gs ns:ℕ→ℕ)(_hg :Tendsto gs atTop atTop)(lam:ℝ)(_hlam :0<lam)
    (_hd :Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (f:ℝ→ℝ)(T B:ℝ)(_hf :HuangTest f T B)
    (_hsm :ContDiff ℝ (⊤:ℕ∞) f),
    (∀ᶠm in atTop,Integrable (fun X:(G₀).Moduli (gs m) (ns m) (fun _=>0)=>
      huangPrimitiveOrbital (H₀) X f T/(gs m:ℝ)) (wpProbability (G₀) (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:(G₀).Moduli (gs m) (ns m) (fun _=>0),
      |huangPrimitiveOrbital (H₀) X f T/(gs m:ℝ)-orbitalFunctional (M₀) lam f T|
        ∂wpProbability (G₀) (gs m) (ns m)) atTop (𝓝 0) :=
  original_full_orbital_l1 H₀ T₀ μ₀ A₀ AC₀ B₀ W₀ J₀ M₀ D₀

end WP.V5.NonsimpleL2
