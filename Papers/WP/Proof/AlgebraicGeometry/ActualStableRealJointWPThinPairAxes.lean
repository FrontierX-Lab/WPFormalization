import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairUniform

/-! Recover the two single-gap errors from axes of the very same exterior event. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

open Graft PairList Sweep Physical.Surgery
open Cutting WP.Analysis.DifferentialPolynomials
open ComplexEtale ComplexEtale.Forget
open Collision (stable_succ)

namespace TwoCaps

variable {g n : ℕ} (hs : 2 < 2 * g + n) (i j : Fin n) (R S : ℝ)

local notation "hs₁" => stable_succ hs
local notation "Z" => (0 : Fin n → ℝ)
local notation "Z₁" => (0 : Fin (n + 1) → ℝ)


variable (hg : 3 ≤ g) (h : i ≠ j)
local notation "Y₀" => root hg (n + 2)
local notation "p₀" A:max => ((A) (0,false)).val
local notation "p₁" A:max => ((A) (0,true)).val
local notation "p₂" A:max => ((A) (1,false)).val
local notation "p₃" A:max => ((A) (1,true)).val

theorem no_band (a b : Fin (n + 2)) : band hg a b 0 = ∅ := by
  ext x
  simp [band,not_lt,(pairMoment_bounds a b x).1]

theorem single_gap (k : Fin (n + 1)) (a b : Fin (n + 2)) (hab : b ≠ a)
    (hR : 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound) :
    ((Y₀).ν ((band hg a b R)ᶜ)).toReal - cap hs₁ k R = - marginalGap hs k R := by
  have hf : (Y₀).ν univ ≠ ⊤ := by
    rw [measure_volume]
    exact actualWPModuliMeasure_finite _ _ _ (Y₀).hs (Y₀).hp
  have hm : MeasurableSet (band hg a b R) :=
    measurableSet_lt (measurable_pairMoment _ _) measurable_const
  have hu : ((Y₀).ν univ).toReal = boundaryValue g (n + 2) 0 :=
    ShortExit.cusp_value (show 2 < 2 * g + (n + 1) by omega)
  have hb : ((Y₀).ν (band hg a b R)).toReal = intervalMass g k 0 R :=
    marginal hg k hR.1 hR.2.1 hR.2.2 a b hab
  rw [measure_compl hm (ne_top_of_le_ne_top hf (measure_mono (subset_univ _))),
    ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) hf,hu,hb,marginalGap]
  ring

variable (A : Pairs (root hg (n + 2)) 2)
    (hR : 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound)
    (hS : 0 < S ∧ S ≤ 1 / 2 ∧ S ≤ ShortExit.bound)

include h hR in
theorem right_gap :
    exteriorMass hg A R 0 - both hs i j R 0 = - marginalGap hs i.succ R := by
  have hab : p₁ A ≠ p₀ A := fun he =>
    A.injective.ne (show (0,true) ≠ ((0 : Fin 2),false) by simp) (Subtype.ext he)
  rw [exteriorMass,outside,no_band,compl_empty,inter_univ,zero_right hs i j R h]
  exact single_gap hs R hg i.succ _ _ hab hR

include hS in
theorem left_gap :
    exteriorMass hg A 0 S - both hs i j 0 S = - marginalGap hs j.succ S := by
  have hcd : p₃ A ≠ p₂ A := fun he =>
    A.injective.ne (show (1,true) ≠ ((1 : Fin 2),false) by simp) (Subtype.ext he)
  rw [exteriorMass,outside,no_band,compl_empty,univ_inter,zero_left]
  exact single_gap hs S hg j.succ _ _ hcd hS

end TwoCaps

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
