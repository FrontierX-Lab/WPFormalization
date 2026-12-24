import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Literal
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Complete
import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.StableFiniteLimit
import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.WeightLimit
import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.SimpleWeightLimit
import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.EndpointProduct
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarStatements
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseUniformShift
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapStarPrefactor
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapStarWeights
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapDisjointMoments
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryFamily
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Critical orbital limits, fixed genus products and dense caps on the common WP source. -/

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


namespace WP.V5.Stage1.OrbitalEndpoint

open scoped BigOperators
open WP WP.External WP.V5.Spectral WP.Task2.CoefficientsWindows Set MeasureTheory Filter

theorem joint_criticalOrbitalFunctional_eq_source :
    ∀ (f : ℝ→ℝ) (T : ℝ),
    criticalOrbitalFunctional (M₀) f T=
      1/((2*Real.pi^2)*xCritical)*(∫L in Ioi (0 : ℝ),criticalSimpleIntegrand jointTheory (G₀) f
        L)+
      ∑'q : ℕ×ℕ,if hs : Stable 0 (q.1+q.2) ∧ 1≤q.2 then
        (xCritical^((q.1 : ℤ)-1)/((q.1.factorial : ℝ)*(q.2.factorial : ℝ)*(2*Real.pi^2)^q.2))*
          ∫L : Fin q.2→ℝ in {L | ∀i,0<L i},NonsimpleFunctional.normalizedFibre (M₀) q.1 q.2 hs.1
            L f T*
            ((∑j : Fin q.2,boundaryFactor y₀ (L j)*
              ∏i∈Finset.univ.erase j,(planarCapSeries jointTheory (G₀) (L i) xCritical).re)*∏i,L
                i)
      else 0 :=
  criticalOrbitalFunctional_eq_source M₀

end WP.V5.Stage1.OrbitalEndpoint

namespace WP.V5.Stage1.OrbitalEndpoint

open scoped BigOperators
open WP WP.External WP.V5.Spectral WP.Task2.CoefficientsWindows Set MeasureTheory Filter

theorem joint_criticalOrbitalFunctional_cutoff_independent :
    ∀ (f : ℝ→ℝ) (T U : ℝ)
    (_hfT : ∀t,T < |t| → f t=0) (_hfU : ∀t,U < |t| → f t=0),
    criticalOrbitalFunctional (M₀) f T=criticalOrbitalFunctional (M₀) f U :=
  criticalOrbitalFunctional_cutoff_independent M₀

end WP.V5.Stage1.OrbitalEndpoint

namespace WP.V5.Stage1.OrbitalEndpoint

open scoped BigOperators _root_.Topology
open WP WP.External WP.V5.Spectral Set Filter MeasureTheory

theorem joint_cusp_dominated_functional_smooth_source :
    ∀ (f : ℝ→ℝ) (_hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (_hcompact : HasCompactSupport f) (_heven : Function.Even f),
    ∃T B : ℝ,0<T ∧ 0<B ∧ HuangTest f T B ∧
      IntegrableOn (criticalSimpleIntegrand jointTheory (G₀) f) (Ioi (0 : ℝ)) ∧
      (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k →
        Integrable (fun L : Fin k→ℝ=>NonsimpleFunctional.normalizedFibre (M₀) a k hs L f T*
          criticalCapWeight jointTheory (G₀) L) volume) ∧
      HasSum (fun q : ℕ×ℕ=>criticalTypeContribution (M₀) q f T) (criticalNonsimpleFunctional
        (M₀) f T) ∧
      (∃s : Finset (ℕ×ℕ),∀q∉s,criticalTypeContribution (M₀) q f T=0) ∧
      Tendsto (fun lam : ℝ=>lam⁻¹*PositiveFunctional.orbitalFunctional (M₀) lam f T) atTop
        (𝓝 (criticalOrbitalFunctional (M₀) f T)) :=
  cusp_dominated_functional_smooth_source M₀ W₀ J₀ D₀

end WP.V5.Stage1.OrbitalEndpoint

namespace WP.V5.FixedGenusConvolution

open Filter Finset Real Set WP.V5.Stage1.CapProductTails
open scoped _root_.Topology BigOperators
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph

theorem joint_actual_mixed_boundary_product_critical_limit :
    ∀ {b t : ℕ} (_hb : 0 < b) (g p : Fin b → ℕ) (_hs : ∀ i, Stable (g i) (p i)) (_hp : ∀ i, 1 ≤
      p i)
    (q : Fin t → ℕ) (_hq : ∀ i, 1 ≤ q i) (_hq2 : ∀ i, q i ≤ 2) (L₀ : ℝ) (_hL₀ : 0 ≤ L₀),
    let a := fun i => (5*(g i:ℝ)-5)/2+p i
    let A := ∑ i, a i
    0 < A ∧ ∃ B : Fin b → ℝ, (∀ i, 0 < B i) ∧ ∃ M : ℝ, 0 < M ∧
      ∀ (L : ∀ i, Fin (p i) → ℝ) (K : ∀ i, Fin (q i) → ℝ),
        (∀ i j, L i j ∈ Icc (0:ℝ) L₀) → (∀ i j, K i j ∈ Icc (0:ℝ) L₀) →
        let F := (∏ i, boundarySeries jointTheory (G₀) (g i) (p i) (L i))*capProductSeries
          jointTheory (G₀) t q K
        let limit := ((∏ i, ((∏ j, boundaryFactor y₀ (L i j))*(B i/xCritical^(p i)))*Gamma (a
          i))/Gamma A) *
          (∏ i, singleBoundaryValue jointTheory (G₀) 0 (q i) (K i) xCritical)
        (∀ n : ℕ, 0 ≤ PowerSeries.coeff n F*xCritical^n ∧
          PowerSeries.coeff n F*xCritical^n ≤ M*powerTail (A-1) n) ∧ 0 < limit ∧
        Tendsto (fun n : ℕ => PowerSeries.coeff n F*xCritical^n / (n:ℝ)^(A-1)) atTop (𝓝 limit) :=
  actual_mixed_boundary_product_critical_limit jointTheory G₀

end WP.V5.FixedGenusConvolution

namespace WP.V5.FixedGenusClassified

open Filter Set
open scoped _root_.Topology BigOperators
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ClassifiedWeight WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.GraphLabels WP.V5.Stage1.CarrierBox
open WP.V5.Stage1.StableGenusGamma

theorem joint_actual_fixed_genus_labeled_weight_scaled_limit :
    ∀ (g hRoot k σ u₀ v₀ w c : ℕ) (p : Fin w → ℕ) (h a kC : Fin c → ℕ)
    (_hc : c=1 ∨ c=2) (_hw : 0 < w) (_hp : ∀ i, 1 ≤ p i)
    (_hgenus : (∑ i,h i)=hRoot) (_hCarrierSlots : (∑ i,kC i)=k)
    (_hCarrier : ∀ i, Stable (h i) (a i+kC i)) (_hSlots : (∑ i,p i)+u₀+2*v₀+2*σ=k)
    (_hConnected : u₀+v₀+w+c≤k-σ+1) (_hg : fixedGraphGenusDeficit hRoot k σ (u₀+v₀+w) c≤g)
    (L₀ : ℝ) (_hL₀ : 0 ≤ L₀),
    let N := g-fixedGraphGenusDeficit hRoot k σ (u₀+v₀+w) c
    let I := {j : Fin w → Fin (N+1) // j ∈ stableGenusAllocations w N p}
    let A := (5*(N:ℝ)-5*w)/2 + ∑ i, (p i:ℝ)
    let B := (5*(hRoot:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2
    let q := capDegrees u₀ v₀
    let Q : ℝ := (2*Real.pi^2)^((σ:ℤ)-(k:ℤ))/(∏ i,((a i).factorial:ℝ))
    ∃ C : ℝ, 0 < C ∧ ∃ D : I → Fin w → ℝ, (∀ j i, 0 < D j i) ∧
      ∀ (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (R : ∀ i, Fin (kC i) → ℝ),
        (∀ i j, Lc i j ∈ Icc (0:ℝ) L₀) → (∀ i j, Ls i j ∈ Icc (0:ℝ) L₀) →
        (∀ i j, R i j ∈ Icc (0:ℝ) L₀) →
        Tendsto (fun n : ℕ => classifiedLabeledWeight jointTheory (G₀) hRoot k σ u₀ v₀ w c p h a
          kC g n Lc Ls R /
          (n:ℝ)^c*(n:ℝ)^B) atTop
          (𝓝 ((((∑ j : I, (∏ i, ((∏ l, boundaryFactor y₀ (Ls i l))*(D j i/xCritical^(p i)))*
            Real.Gamma ((5*(j.val i:ℝ)-5)/2+p i))/Real.Gamma A)*
            (∏ i, singleBoundaryValue jointTheory (G₀) 0 (q i) (Lc i) xCritical))*xCritical^(∑
              i,a i)/C) *
            (Q*normalizedCarrierVolumeProduct jointTheory (G₀) h a kC R))) :=
  actual_fixed_genus_labeled_weight_scaled_limit jointTheory G₀

end WP.V5.FixedGenusClassified

namespace WP.V5.FixedGenusClassified

open Filter Set
open scoped _root_.Topology BigOperators
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ClassifiedWeight WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.StableGenusGamma

theorem joint_actual_fixed_genus_simple_labeled_weight_scaled_limit :
    ∀ (g q u₀ v₀ w : ℕ) (_hq : q=1 ∨ q=2) (_hw : 0 < w) (p : Fin w → ℕ) (_hp : ∀ i, 1 ≤ p i)
    (_hSlots : (∑ i,p i)+u₀+2*v₀=2*q) (_hConnected : u₀+v₀+w≤q+1)
    (_hg : fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q ≤ g) (L₀ : ℝ) (_hL₀ : 0 ≤ L₀),
    let N := g-fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q
    let I := {j : Fin w → Fin (N+1) // j ∈ stableGenusAllocations w N p}
    let A := (5*(N:ℝ)-5*w)/2 + ∑ i, (p i:ℝ)
    let B := (3*(q:ℝ)-3*u₀-v₀)/2
    let s := capDegrees u₀ v₀
    ∃ C : ℝ, 0 < C ∧ ∃ D : I → Fin w → ℝ, (∀ j i, 0 < D j i) ∧
      ∀ (Lc : ∀ i, Fin (s i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i j, Lc i j ∈ Icc (0:ℝ) L₀) → (∀ i j, Ls i j ∈ Icc (0:ℝ) L₀) →
        Tendsto (fun n : ℕ => actualSimpleClassifiedLabeledWeight jointTheory (G₀) q u₀ v₀ w p g
          n Lc Ls /
          (n:ℝ)^q*(n:ℝ)^B) atTop
          (𝓝 ((((∑ j : I, (∏ i, ((∏ l, boundaryFactor y₀ (Ls i l))*(D j i/xCritical^(p i)))*
            Real.Gamma ((5*(j.val i:ℝ)-5)/2+p i))/Real.Gamma A)*
            (∏ i, singleBoundaryValue jointTheory (G₀) 0 (s i) (Lc i) xCritical))/C) *
              (2*Real.pi^2)^(-(q:ℤ)))) :=
  actual_fixed_genus_simple_labeled_weight_scaled_limit jointTheory G₀

end WP.V5.FixedGenusClassified

namespace WP.V5.FixedGenusConvolution

open Filter Set
open scoped BigOperators _root_.Topology
open WP WP.External WP.V5.Stage1.FixedGenusTails WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CapProductTails

theorem joint_actual_unstable_cap_endpoint_product :
    ∀ (b : ℕ) (q : Fin b → ℕ) (_hq : ∀ i, 1 ≤ q i) (_hq2 : ∀ i, q i ≤ 2)
    (L₀ : ℝ) (_hL₀ : 0 ≤ L₀) (K : ∀ i, Fin (q i) → ℝ)
    (_hK : ∀ i j, K i j ∈ Icc (0:ℝ) L₀),
    capProductValue jointTheory (G₀) b q K xCritical = ∏ i, singleBoundaryValue jointTheory (G₀)
      0 (q i) (K i) xCritical :=
  actual_unstable_cap_endpoint_product jointTheory G₀

end WP.V5.FixedGenusConvolution

namespace WP.V5.DenseGeometry

open WP.RandomGeometry Filter Set Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem joint_dense_coefficient_shifts :
    ∀ (n : ℕ → ℕ)
    (_hn : DenseGrowth n),
    ∀ C : ℝ, 0 < C → ∀ e : ℝ, 0 < e → ∀ᶠ g : ℕ in atTop,
      ∀ u : ℕ, (u : ℝ) ≤ C / denseEpsilon g (n g) →
      |realCoeff (iteratedDeriv 1 (Phi jointTheory g)) (n g - 1 - u) /
        (realCoeff (iteratedDeriv 1 (Phi jointTheory g)) (n g - 1) *
          primitiveSaddleX g (n g) ^ u) - 1| ≤ e :=
  dense_coefficient_shifts jointTheory

end WP.V5.DenseGeometry

namespace WP.V5.DenseShifts

open Set Filter WP.RandomGeometry WP.V5.DenseGeometry
open scoped _root_.Topology

theorem joint_dense_shifts_uniform :
    ∀ (n : ℕ → ℕ) (_hn : DenseGrowth n)
    (C : ℝ) (η : ℝ) (_hη : 0 < η),
    ∀ᶠ g in atTop, ∀ u : ℕ, (u : ℝ) ≤ C/denseEpsilon g (n g) →
      |shiftedRatio jointTheory g (n g) u-1| ≤ η :=
  dense_shifts_uniform jointTheory

end WP.V5.DenseShifts

namespace WP.V5.DenseCapCount

open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped _root_.Topology BigOperators

theorem joint_cap_star_root_coefficient :
    ∀ (g n K r : ℕ)
    (_hg : 2 ≤ g) (_hKr : r+1 ≤ K) (_hKn : K ≤ n),
    (n.descFactorial K : ℝ) *
        (volumeModel jointTheory g (n-K+r+1) / volumeModel jointTheory g n) =
      ((n : ℝ) * ((n-K+r).descFactorial r : ℝ) /
        (2*Real.pi^2)^(K-(r+1))) *
        (realCoeff (iteratedDeriv 1 (Phi jointTheory g)) (n-K+r) /
         realCoeff (iteratedDeriv 1 (Phi jointTheory g)) (n-1)) :=
  cap_star_root_coefficient jointTheory

end WP.V5.DenseCapCount

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.DenseShifts WP.V5.EndpointWaists
open scoped ENNReal _root_.Topology

theorem joint_cap_star_score_base_eq :
    ∀ (g n r : ℕ) (j : Fin (r+1) → ℕ)
    (_hg : 2 ≤ g) (_hK : (∑ i, (j i + 2)) ≤ n)
    (s t : Fin (r+1) → ℝ) (_hst : ∀ i, s i ≤ t i),
    let k := fun i => j i+2
    let kTotal := ∑ i, k i
    generalPlanarStarWindowBase jointTheory g n (r+1) k (capStarScoreWindow jointTheory g n
      (r+1) j s t) =
      (denseCapLabelFactor n kTotal r * shiftedRatio jointTheory g n (kTotal-(r+1))) *
        ∏ i, (t i ^ 2 - s i ^ 2) * denseCapMarkWeight jointTheory (primitiveSaddleX g n) (j i) :=
  cap_star_score_base_eq jointTheory

end WP.V5.DenseCapCount

namespace WP.V5.DenseCapCount

open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped _root_.Topology BigOperators

theorem joint_dense_cap_star_prefactor_uniform :
    ∀ (n : ℕ → ℕ) (_hn : DenseGrowth n)
    (r : ℕ) (C δ : ℝ) (_hδ : 0 < δ),
    ∀ᶠ g in atTop, ∀ K : ℕ, r+1 ≤ K → K ≤ n g →
      (K : ℝ) ≤ C / denseEpsilon g (n g) →
      |denseCapLabelFactor (n g) K r * shiftedRatio jointTheory g (n g) (K-(r+1)) - 1| ≤ δ :=
  dense_cap_star_prefactor_uniform jointTheory

end WP.V5.DenseCapCount

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.DenseShifts WP.V5.DenseScales WP.V5.EndpointWaists
open scoped ENNReal _root_.Topology

theorem joint_original_ordered_disjoint_cap_factorial_block_tendsto :
    ∀ (n : ℕ → ℕ) (_hn : DenseGrowth n)
    (_hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ)^3) atTop (𝓝 0))
    (r : ℕ) (s t a b : Fin (r+1) → ℝ)
    (_hs : ∀ i, 0 ≤ s i) (_hst : ∀ i, s i ≤ t i)
    (_ha : ∀ i, 0 ≤ a i) (_hab : ∀ i, a i < b i),
    Tendsto (fun g => disjointCapRectangleMoment T₀ g (n g) (r+1) s t a b) atTop
      (𝓝 (∏ i, (t i ^ 2-s i ^ 2) * (capMarkGammaLaw : Measure ℝ).real (Ioc (a i) (b i)))) :=
  original_ordered_disjoint_cap_factorial_block_tendsto T₀ μ₀

end WP.V5.DenseCapCount
