import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalExit
import Papers.WP.Proof.Geometry.ActualReflectionChamberCover

/-! An exterior wall cuts out an open shadow in physical arclength coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar

def numerator (A : SL(2, ℝ)) (z : ℍ) :=
  polynomial A z.re + A 0 0 * z.im * (A 1 0 * z.im)

theorem exterior_iff (A : SL(2, ℝ)) (z : ℍ) :
    (A • z).re < 0 ↔ numerator A z < 0 := by
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply, Complex.div_re,
    ← add_div]
  have h := Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero (A : GL (Fin 2) ℝ) z)
  apply (div_lt_iff₀ h).trans
  simp [numerator, polynomial]

theorem numerator_fermi (A : SL(2, ℝ)) (t s : ℝ) :
    numerator A (fermiPoint t s) * Real.cosh t =
      polynomial A (Real.exp s) * Real.sinh t +
        numerator A (fermiPoint 0 s) * Real.exp (-t) := by
  have he : Real.exp (-t) = Real.cosh t - Real.sinh t := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  have h₁ (r : ℝ) : (fermiPoint r s).re = Real.exp s * Real.sinh r / Real.cosh r := rfl
  have h₂ (r : ℝ) : (fermiPoint r s).im = Real.exp s / Real.cosh r := rfl
  simp only [numerator, polynomial, h₁, h₂, Real.sinh_zero, Real.cosh_zero, mul_zero, div_one, he]
  field_simp
  linear_combination -A 0 0 * A 1 0 * Real.exp s ^ 2 * Real.cosh_sq_sub_sinh_sq t

theorem reaches (A : SL(2, ℝ)) (s : ℝ) (h : polynomial A (Real.exp s) < 0) :
    ∀ᶠ t in atTop, (A • fermiPoint t s).re < 0 := by
  obtain ⟨hi, _, hr⟩ := normal_end s
  have ht : Tendsto (fun t => numerator A (fermiPoint t s)) atTop
      (𝓝 (polynomial A (Real.exp s))) := by
    have hc : Continuous (polynomial A) := by unfold polynomial; fun_prop
    simpa only [mul_zero, add_zero, Function.comp_apply, numerator] using
      ((hc.tendsto _).comp hr).add
        ((hi.const_mul (A 0 0)).mul (hi.const_mul (A 1 0)))
  exact (ht.eventually (gt_mem_nhds h)).mono fun t he => (exterior_iff _ _).mpr he

theorem enters (A : SL(2, ℝ)) (s t : ℝ) (ht : 0 < t)
    (h₀ : 0 ≤ (A • fermiPoint 0 s).re) (h : (A • fermiPoint t s).re < 0) :
    polynomial A (Real.exp s) < 0 := by
  have hn := mul_neg_of_neg_of_pos ((exterior_iff _ _).mp h) (Real.cosh_pos t)
  rw [numerator_fermi] at hn
  have hc : 0 ≤ numerator A (fermiPoint 0 s) := test _ _ h₀
  have hs : 0 ≤ Real.sinh t := (Real.sinh_pos_iff.mpr ht).le
  by_contra! he
  exact hn.not_ge (add_nonneg (mul_nonneg he hs) (mul_nonneg hc (Real.exp_pos _).le))

end WP.Geometry.HyperbolicGaps.Normal
