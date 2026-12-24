import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairCap

/-! Two-pair inclusion and exclusion with the measured single-pair marginals. -/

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


open MeasureTheory

theorem exclusion {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (hf : μ univ ≠ ⊤) {U V : Set Y} (hu : MeasurableSet U) (hv : MeasurableSet V) :
    (μ (Uᶜ ∩ Vᶜ)).toReal = (μ univ).toReal - (μ U).toReal - (μ V).toReal +
      (μ (U ∩ V)).toReal := by
  have hm (A : Set Y) : μ A ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono (subset_univ A))
  have he := congrArg ENNReal.toReal (measure_union_add_inter U hv (μ := μ))
  rw [ENNReal.toReal_add (hm _) (hm _),ENNReal.toReal_add (hm _) (hm _)] at he
  rw [← compl_union,measure_compl (hu.union hv) (hm _),
    ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) hf]
  linarith

theorem error_two {U V A B X : ℝ} (hX : X = U - A - B + V) {C D W : ℝ} :
    X - W = (V - (U - C - D + W)) - (A - (U - C)) - (B - (U - D)) := by
  rw [hX]
  ring

variable (hg : 3 ≤ g)
local notation "Y₀" => root hg (n + 2)

def band (a b : Fin (n + 2)) (R : ℝ) : Set (Y₀).Q :=
  {x | pairMoment a b x < R ^ 2 / 2}

def outside (a b c d : Fin (n + 2)) (R S : ℝ) :=
  ((Y₀).ν ((band hg a b R)ᶜ ∩ (band hg c d S)ᶜ)).toReal

theorem outside_mass {a b c d : Fin (n + 2)} (hab : b ≠ a) (hcd : d ≠ c)
    (hR : 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound)
    (hS : 0 < S ∧ S ≤ 1 / 2 ∧ S ≤ ShortExit.bound) :
    outside hg a b c d R S = boundaryValue g (n + 2) 0 -
      intervalMass g i.succ 0 R - intervalMass g j.succ 0 S +
      ((Y₀).ν (band hg a b R ∩ band hg c d S)).toReal := by
  have hf : (Y₀).ν univ ≠ ⊤ := by
    rw [measure_volume]
    exact actualWPModuliMeasure_finite _ _ _ (Y₀).hs (Y₀).hp
  have hm (p q : Fin (n + 2)) (x : ℝ) : MeasurableSet (band hg p q x) :=
    measurableSet_lt (measurable_pairMoment _ _) measurable_const
  refine (exclusion (Y₀).ν hf (hm a b R) (hm c d S)).trans ?_
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (ShortExit.cusp_value (show 2 < 2 * g + (n + 1) by omega))
      (marginal hg i.succ hR.1 hR.2.1 hR.2.2 a b hab))
      (marginal hg j.succ hS.1 hS.2.1 hS.2.2 c d hcd)) rfl

local notation "p₀" A:max => ((A) (0,false)).val
local notation "p₁" A:max => ((A) (0,true)).val
local notation "p₂" A:max => ((A) (1,false)).val
local notation "p₃" A:max => ((A) (1,true)).val

def exteriorMass (A : Pairs (Y₀) 2) (R S : ℝ) :=
  outside hg (p₀ A) (p₁ A) (p₂ A) (p₃ A) R S

theorem raw_two (A : Pairs (Y₀) 2) :
    raw (Y₀) [R,S] A = band hg (p₀ A) (p₁ A) R ∩ band hg (p₂ A) (p₃ A) S := by
  ext x
  constructor
  · intro h
    exact ⟨h 0,h 1⟩
  rintro ⟨h₀,h₁⟩ k
  fin_cases k
  · exact h₀
  exact h₁

def marginalGap (i : Fin (n + 1)) (R : ℝ) :=
  intervalMass g i 0 R - (boundaryValue g (n + 2) 0 - cap hs₁ i R)

theorem defect (h : i ≠ j)
    (hR : 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound)
    (hS : 0 < S ∧ S ≤ 1 / 2 ∧ S ≤ ShortExit.bound)
    (A : Pairs (Y₀) 2) :
    exteriorMass hg A R S - both hs i j R S =
      (((Y₀).ν (raw (Y₀) [R,S] A)).toReal - boxIntegral (boundaryValue g n) [(i,R),(j,S)] 0)
      - marginalGap hs i.succ R - marginalGap hs j.succ S := by
  have hab : p₁ A ≠ p₀ A := fun he =>
    A.injective.ne (show (0,true) ≠ ((0 : Fin 2),false) by simp) (Subtype.ext he)
  have hcd : p₃ A ≠ p₂ A := fun he =>
    A.injective.ne (show (1,true) ≠ ((1 : Fin 2),false) by simp) (Subtype.ext he)
  rw [exteriorMass,raw_two R S hg A,corner hs i j R S h]
  exact error_two (outside_mass i j R S hg hab hcd hR hS)

end TwoCaps

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
