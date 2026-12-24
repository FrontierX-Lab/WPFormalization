import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPRejectionCover

/-! A uniform K.11 estimate on canonical WP, simultaneous in all twists and labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Critical.DisjointPants
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

open WP.V5.Stage1.OriginalIntersections

open WP.V5.GenuineChildCut WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (hI : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "W₀" => actualCanonicalPositiveWPSource I hI
local notation "T₀" => actualCanonicalWPMulticurveTopology I hI
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I hI
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I hI
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I hI

local notation "G₀" => actualWeilPeterssonGeometryOfCohomologicalComparison I hI
local notation "J₀" => actualCanonicalWPCuts I hI

open WP.V5.Stage1.CoherentLift

local notation "RG₀" => actualCanonicalWPRestriction I hI

open Filter
open scoped _root_.Topology
open private badRelativeOrbits complete_bad_relative_orbit_integral_bound from
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderProbability

set_option maxHeartbeats 2400000 in
-- The normalization and all relative integrals are computed in the actual WP family.
theorem canonical_wp_K11_uniform_cover (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ,
      (∀ᶠ g in atTop, 2*k ≤ n g ∧ ((n g-k:ℕ):ℝ) ≤ Real.sqrt g) →
      ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hn : 2*k ≤ n g)
        (o : PantsStarOrbit (T₀) g (n g) k) (D : ClassicalBorderedSlices (W₀))
        (s : PositiveOldLengths k) (S R : ℝ),
        0 ≤ S → 0 ≤ R → (∀ i, s.val i ≤ S) →
        ∃ U : Set ((G₀).Moduli g (n g-k) (markedComplementLengths hn s)),
          MeasurableSet U ∧
          (∀ Y p, ReadsFixedWPComplement (AC) (J₀) (W₀) D o hg hn s Y p →
            ∀ l hx, physicalRejection I hI o hg p S R l hx → Y ∈ U) ∧
          markedComplementWP hn s U ≤
            ENNReal.ofReal (C*Real.exp (C*(S+R+1))*(1+S+R)^C*(g:ℝ)^(-1/2:ℝ)) := by
  classical
  have MI := actual_canonical_WP_mirzakhaniIntegration I hI
  obtain ⟨A₀,hA₀,hNum⟩ := complete_bad_relative_orbit_integral_bound (T:=T₀) MI k
  let C := max ((8:ℝ)^4*A₀) (max ((k:ℝ)/2+8) 4)+1
  have hCA : (8:ℝ)^4*A₀ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCK : (k:ℝ)/2+8 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans
    (le_add_of_nonneg_right zero_le_one))
  have hC4 : 4 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans
    (le_add_of_nonneg_right zero_le_one))
  have hC : 0 < C := by linarith
  refine ⟨C,hC,?_⟩
  intro n hN
  have hNc : ∀ᶠ g in atTop, 1≤n g-k ∧ ((n g-k:ℕ):ℝ)≤Real.sqrt g :=
    hN.mono (fun g h => ⟨by omega,h.2⟩)
  filter_upwards [hNum (fun g => n g-k) hNc] with g hNg
  intro hg hn o D s S R hS hR hs
  let hr : k ≤ n g-k := by omega
  let L := 4*(S+(2*R+1))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hss (i : Fin k) : s.val i ∈ Icc 0 S := ⟨(s.property i).le,hs i⟩
  obtain ⟨U,hU,hu,hμ⟩ := canonical_wp_rejection_cover I hI D o hg hn hk s S R hS hR
  have hRaw := hμ.trans (hNg hr s.val S L hS hL hss)
  refine ⟨U,hU,hu,hRaw.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hInt : (k:ℝ)*S/2+L ≤ C*(S+R+1) := by
    calc
      _ ≤ ((k:ℝ)/2+8)*(S+R+1) := by
        dsimp only [L]
        nlinarith [mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hR, (Nat.cast_nonneg k : 0≤(k:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCK (by positivity)
  have hBase : 1 ≤ 1+S+R := by linarith
  have hPoly : (1+L)^4 ≤ (8:ℝ)^4*(1+S+R)^C := by
    calc
      _ ≤ (8*(1+S+R))^4 := by
        apply pow_le_pow_left₀ (by positivity)
        dsimp only [L]
        linarith
      _ = (8:ℝ)^4*(1+S+R)^(4:ℝ) := by rw [Real.rpow_ofNat, mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hBase hC4)
        (by positivity)
  have hExp := Real.exp_le_exp.mpr hInt
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg g) _)
  calc
    _ ≤ A₀*Real.exp (C*(S+R+1))*((8:ℝ)^4*(1+S+R)^C) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hExp hA₀.le) hPoly (by positivity) (by positivity)
    _ = ((8:ℝ)^4*A₀)*Real.exp (C*(S+R+1))*(1+S+R)^C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCA (Real.exp_pos _).le) (by positivity)

end WP.V5.Stage1.LiteralCutTransplant
