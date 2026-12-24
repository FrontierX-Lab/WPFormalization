import Papers.WP.Proof.RandomGeometry.GeneralPlanarSingleCurveMoments
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarIntegralAsymptotics
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarPrefactor
import Papers.WP.Proof.RandomGeometry.PantsFixedOrderAsymptotics
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptotics
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsCutMoments
import Papers.WP.Proof.RandomGeometry.PantsMoments
import Papers.WP.Proof.RandomGeometry.PantsOrderedMoments
import Papers.WP.Proof.RandomGeometry.PrimitiveNonseparatingRare
import Papers.WP.Proof.RandomGeometry.PrimitivePlanarCoefficientIdentity
import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingRare
import Papers.WP.Proof.Spectral.Cusps.PantsCanonicalRanked
import Papers.WP.Proof.Spectral.PantsConsequences
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.ActualDisjointComplement
import Papers.WP.Proof.V5.ShortCurves.Statements

/-! Counting windows on the canonical WP family, with the actual collars,
cut components and ranked positive Laplacian spectrum. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.RandomGeometry WP.V5.GenuineChildCut
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open Filter Set MeasureTheory Function
open scoped _root_.Topology ENNReal

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "C₀" => actual_joint_wp_cut_source.2.2.2.2.1
local notation "M₀" => actual_joint_wp_cut_source.2.2.2.2.2.1
local notation "AC₀" => actual_joint_wp_cut_source.2.2.1

namespace WP.RandomGeometry

theorem actual_wp_pants_first_moment_eq_cut :
    ∀ {g n : ℕ} (_hg : 2 ≤ g) (_hn : 2 ≤ n)
    (L : ℝ) (_hL : L < 2*Real.arsinh 1),
    (∫X : (G₀).Moduli g n (fun _ => 0), ((H₀).pantsCount X L : ℝ) ∂wpProbability (G₀) g n) =
      pantsFirstCutIntegral jointTheory g n L :=
  pants_first_moment_eq_cut G₀ H₀ T₀ C₀ M₀

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_pants_second_factorial_moment_eq_cut :
    ∀ {g n : ℕ} (_hg : 2 ≤ g) (_hn : 4 ≤ n)
    (L : ℝ) (_hL : L < 2*Real.arsinh 1),
    (∫X : (G₀).Moduli g n (fun _ => 0),
      ((H₀).pantsCount X L : ℝ)*(((H₀).pantsCount X L : ℝ)-1) ∂wpProbability (G₀) g n) =
      pantsSecondCutIntegral jointTheory g n L :=
  pants_second_factorial_moment_eq_cut G₀ H₀ T₀ C₀ M₀

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_pants_first_cut_asymptotic :
    ∀ (n : ℕ → ℕ) (L : ℕ → ℝ)
    (_hn : Tendsto n atTop atTop) (_hL0 : ∀ᶠ g in atTop, 0 ≤ L g)
    (_hLne : ∀ᶠ g in atTop, L g ≠ 0) (_hL : Tendsto L atTop (𝓝 0)),
    Tendsto (fun g => pantsFirstCutIntegral jointTheory g (n g) (L g)/
      (pantsScale g (n g)*(L g)^2)) atTop (𝓝 1) :=
  pants_first_cut_asymptotic jointTheory

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_pants_second_cut_asymptotic :
    ∀ (n : ℕ → ℕ) (L : ℕ → ℝ)
    (_hn : Tendsto n atTop atTop) (_hL0 : ∀ᶠ g in atTop, 0 ≤ L g)
    (_hLne : ∀ᶠ g in atTop, L g ≠ 0) (_hL : Tendsto L atTop (𝓝 0)),
    Tendsto (fun g => pantsSecondCutIntegral jointTheory g (n g) (L g)/
      (pantsScale g (n g)*(L g)^2)^2) atTop (𝓝 1) :=
  pants_second_cut_asymptotic jointTheory

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_pants_second_first_base_identity :
    ∀ (g n : ℕ) (L : ℝ)
    (_hg : 1 ≤ g) (_hn : 4 ≤ n) (_hL : L ≠ 0),
    pantsSecondBase jointTheory g n L/(pantsFirstBase jointTheory g n L)^2 =
      (((n:ℝ)-2)*(n-3)/((n:ℝ)*(n-1)))/
        (volumeModel jointTheory g (n-1)^2/
          (volumeModel jointTheory g ((n-1)-1)*volumeModel jointTheory g ((n-1)+1))) :=
  pants_second_first_base_identity jointTheory

end WP.RandomGeometry

namespace WP.V5.Stage1.HTMoments

theorem actual_wp_short_pants_actual_disjoint_and_complement :
    ∀ {g n r : ℕ} (_hg : 1 ≤ g) (X : (G₀).Moduli g n (fun _ => 0))
    (κ : Fin r → (H₀).Primitive g n X) (_hκ : Function.Injective κ)
    (L : ℝ) (_hL : L < 2 * Real.arsinh 1) (_hlen : ∀ i, (H₀).length (κ i) ≤ L)
    (S : Fin r → Finset (Fin n)) (_hS : ∀ i, (H₀).planarSide (κ i) = some (S i))
    (_hCard : ∀ i, (S i).card = 2),
    ∃ (o : (T₀).Orbit g n r) (ho : (T₀).orbitMem o X κ)
      (leaf : Fin r → Fin ((T₀).cut o).components) (root : Fin ((T₀).cut o).components),
      let R := (K₀).cut o X κ ho
      let B := (A₀).model g n X
      Pairwise (Disjoint on fun i => B.curves.trace ((A₀).primitiveEquiv g n X (κ i))) ∧
      Pairwise (Disjoint on fun i =>
          (R.piece (leaf i)).point '' intrinsicInterior (R.piece (leaf i)).model) ∧
      Pairwise (Disjoint on S) ∧
      (∀ i, ((T₀).cut o).cuspSet {leaf i} = S i) ∧
      (∀ i, let Y := R.piece (leaf i)
        Y.model.genus = 0 ∧ Y.model.cusps = 2 ∧ Y.model.boundaries = 1 ∧
        ∀ j, Y.primitiveProjection (Y.boundary.curve j) = (A₀).primitiveEquiv g n X (κ i)) ∧
      root ∉ range leaf ∧ (∀ c, c = root ∨ c ∈ range leaf) ∧
      (R.piece root).model.genus = g ∧
      (R.piece root).model.cusps = n - 2 * r ∧ (R.piece root).model.boundaries = r ∧
      (R.piece root).model.cusps + (R.piece root).model.boundaries = n - r :=
  original_short_pants_actual_disjoint_and_complement A₀ T₀ C₀ AC₀ K₀

end WP.V5.Stage1.HTMoments

namespace WP.RandomGeometry

theorem actual_wp_pants_ordered_window_moments :
    ∀ {g n r : ℕ} (_hg : 2 ≤ g) (_hn : 2*r ≤ n)
    (L : ℝ) (_hL : L < 2*Real.arsinh 1)
    (I : Fin r → Set ℝ) (_hI : ∀i, MeasurableSet (I i)) (_hsub : ∀i, I i ⊆ Set.Icc 0 L),
    (∫X : (G₀).Moduli g n (fun _ => 0), (pantsWindowCount (H₀) X L I : ℝ) ∂wpProbability (G₀) g n) =
      ((n.descFactorial (2*r) : ℝ)/((2:ℝ)^r*cuspVolume (G₀) g n))*
        pantsGeometricWindowIntegral (G₀) g (n-r) r (show r ≤ n-r by omega) I :=
  pants_ordered_window_moments G₀ H₀ T₀ C₀ M₀

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_pants_fixed_volume_ratio :
    ∀ (r : ℕ)
    (n : ℕ → ℕ) (_hn : Tendsto n atTop atTop),
    Tendsto (fun g => (2*g*profileC ((n g:ℝ)/g))^r*
      volumeModel jointTheory g (n g-r)/volumeModel jointTheory g (n g)) atTop (𝓝 1) :=
  pants_fixed_volume_ratio jointTheory

end WP.RandomGeometry

namespace WP.V5.Task2.ShortCurves

theorem actual_wp_fixed_pants_concentration :
    ∀ (n : ℕ → ℕ)
    (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (L : ℝ) (_hL : 0 < L) (_hcollar : L < 2 * Real.arsinh 1),
    ∀ η : ℝ, 0 < η →
      Tendsto (fun g : ℕ => (wpProbability (G₀) g (n g)).real
        {X | η ≤ |((H₀).pantsCount X L : ℝ) /
          (WP.pantsScale g (n g) *
            pantsBoundaryMass (WP.densityY ((n g : ℝ) / g)) L) - 1|})
        atTop (𝓝 0) :=
  fixed_pants_concentration jointTheory G₀ H₀ T₀ C₀ M₀

end WP.V5.Task2.ShortCurves

namespace WP.V5.Task2.ShortCurves

theorem actual_wp_pants_concentration :
    ∀ (n : ℕ → ℕ)
    (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop),
    (∀ (L : ℕ → ℝ), (∀ᶠ g in atTop, 0 < L g) →
      Tendsto L atTop (𝓝 0) →
      Tendsto (fun g : ℕ => WP.pantsScale g (n g) * L g ^ 2) atTop atTop →
      (∀ η : ℝ, 0 < η →
        Tendsto (fun g : ℕ => (wpProbability (G₀) g (n g)).real
          {X | η ≤ |((H₀).pantsCount X (L g) : ℝ) /
            (WP.pantsScale g (n g) * L g ^ 2) - 1|}) atTop (𝓝 0)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun g : ℕ => (wpProbability (G₀) g (n g)).real
          {X | ∃ ℓ, actualJointSpectralGeometry.positiveEigenvalue X
            (Nat.floor ((1 - ε) * (WP.pantsScale g (n g) * L g ^ 2)) - 1) = some ℓ ∧
            ℓ ≤ 6 * L g}) atTop (𝓝 1))) ∧
    (∀ L : ℝ, 0 < L → L < 2 * Real.arsinh 1 →
      ∀ η : ℝ, 0 < η →
        Tendsto (fun g : ℕ => (wpProbability (G₀) g (n g)).real
          {X | η ≤ |((H₀).pantsCount X L : ℝ) /
            (WP.pantsScale g (n g) *
              pantsBoundaryMass (WP.densityY ((n g : ℝ) / g)) L) - 1|})
          atTop (𝓝 0)) :=
  pants_concentration jointTheory G₀ H₀ T₀ C₀ M₀ actualJointSpectralGeometry

end WP.V5.Task2.ShortCurves

namespace WP.RandomGeometry

theorem actual_wp_short_pants_concentration :
    ∀ (n : ℕ → ℕ)
    (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (L : ℕ → ℝ) (_hLp : ∀ᶠ g in atTop, 0 < L g) (_hL : Tendsto L atTop (𝓝 0))
    (_hscale : Tendsto (fun g => pantsScale g (n g) * L g ^ 2) atTop atTop),
    (∀ η : ℝ, 0 < η → Tendsto (fun g => (wpProbability (G₀) g (n g)).real
      {X | η ≤ |((H₀).pantsCount X (L g) : ℝ) /
        (pantsScale g (n g) * L g ^ 2) - 1|}) atTop (𝓝 0)) ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun g => (wpProbability (G₀) g (n g)).real
        {X | ∃ ℓ, actualJointSpectralGeometry.positiveEigenvalue X
            (Nat.floor ((1 - ε) * (pantsScale g (n g) * L g ^ 2)) - 1) = some ℓ ∧
          ℓ ≤ 6 * L g}) atTop (𝓝 1) :=
  short_pants_concentration jointTheory G₀ H₀ T₀ C₀ M₀ actualJointSpectralGeometry

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_primitiveNonseparating_probability_tendsto_zero :
    ∀ (n : ℕ→ℕ)
    (_hn : Tendsto (fun g : ℕ=>(n g:ℝ)/Real.sqrt g) atTop atTop) (t : ℝ) (_ht : 0 ≤ t),
    Tendsto (fun g=>(wpProbability (G₀) g (n g)).real
      {X |∃γ : (H₀).Primitive g (n g) X,(H₀).length γ ≤ t/Real.sqrt (pantsScale g (n g)) ∧
        WP.Critical.IsNonseparating (T₀) γ}) atTop (𝓝 0) :=
  primitiveNonseparating_probability_tendsto_zero T₀ M₀

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_primitiveSeparating_probability_tendsto_zero :
    ∀ (n : ℕ→ℕ)
    (_hn : Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop atTop) (t : ℝ) (_ht : 0 ≤ t),
    Tendsto (fun g=>(wpProbability (G₀) g (n g)).real {X |∃γ : (H₀).Primitive g (n g) X,
      (H₀).length γ ≤ t/Real.sqrt (pantsScale g (n g)) ∧
        IsPositiveGenusSeparating (T₀) γ}) atTop (𝓝 0) :=
  primitiveSeparating_probability_tendsto_zero T₀ M₀

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_generalPlanar_single_curve_moment :
    ∀ {g n : ℕ} (_hg : 2 ≤ g) (k : ℕ) (_hk : 2 ≤ k) (_hkn : k ≤ n)
    (L : ℝ) (_hL : L<2*Real.arsinh 1),
    (∫X : (G₀).Moduli g n (fun _ => 0),((H₀).planarCount X k L:ℝ) ∂wpProbability (G₀) g n) =
      generalPlanarStarWindowCut jointTheory g n 1 (fun _=>k) (fun _=>Set.Icc 0 L) :=
  generalPlanar_single_curve_moment H₀ T₀ C₀ M₀

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_primitive_planar_coefficient_identity :
    ∀ (g n k:ℕ)
    (_hg :2 ≤ g)(_hk :2 ≤ k)(_hkn :k ≤ n),
    (n.choose k:ℝ)*volumeModel jointTheory 0 (k+1) *
      volumeModel jointTheory g (n-k+1)/volumeModel jointTheory g n=
      primitivePlanarWeight jointTheory k*((n:ℝ)/(2*Real.pi^2))*
        (realCoeff (iteratedDeriv 1 (Phi jointTheory g)) (n-k)/
          realCoeff (iteratedDeriv 1 (Phi jointTheory g)) (n-1)) :=
  primitive_planar_coefficient_identity jointTheory

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_general_planar_star_base_asymptotic_fast :
    ∀ (r : ℕ) (k : Fin r → ℕ)
    (lo hi : Fin r → ℝ) (_hk : ∀ i,2 ≤ k i)
    (n : ℕ → ℕ) (_hn : Tendsto (fun g:ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop),
    Tendsto (fun g => generalPlanarStarBase jointTheory g (n g) r k lo hi -
      generalPlanarStarWeight jointTheory r k lo hi (primitiveSaddleX g (n g))) atTop (𝓝 0) :=
  general_planar_star_base_asymptotic_fast jointTheory

end WP.RandomGeometry

namespace WP.RandomGeometry

theorem actual_wp_general_planar_star_scaled_window_asymptotic :
    ∀ (r : ℕ)
    (k : Fin r → ℕ) (_hk : ∀i,2 ≤ k i) (n : ℕ → ℕ)
    (_hnfast : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (lo hi : Fin r → ℝ) (_hlo : ∀i,0 ≤ lo i) (_hab : ∀i,lo i ≤ hi i),
    Tendsto (fun g => generalPlanarStarWindowCut jointTheory g (n g) r k
      (generalPlanarStarScaledWindows r (primitivePlanarEffectiveScale g (n g)) lo hi) -
      generalPlanarStarWeight jointTheory r k lo hi (primitiveSaddleX g (n g))) atTop (𝓝 0) :=
  general_planar_star_scaled_window_asymptotic jointTheory

end WP.RandomGeometry
