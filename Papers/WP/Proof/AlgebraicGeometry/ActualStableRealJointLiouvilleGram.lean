import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvillePeriods

/-! An explicit sum of squares for the imaginary part of the period pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


open scoped ComplexConjugate
variable {d k : ℕ}
local notation "E" => Model d
local notation "I₀" => Fin d
local notation "Z" => Model d × Model d


theorem period_apply (R : I₀ → I₀ → ℝ) (Q : Fin k → I₀ → ℝ) (u : E) (i : I₀) :
    coupled (periodMatrix R Q) u i =
      coupled (fun i j => R i j) u i + Complex.I *
        ∑ a, projectPeriods Q u a * (Q a i : ℂ) := by
  simp only [coupled,periodMatrix,add_mul,Finset.sum_add_distrib]
  congr 1
  simp only [mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [projectPeriods,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem period_pair (R : I₀ → I₀ → ℝ) (Q : Fin k → I₀ → ℝ) (u : E) :
    hpair (periodMatrix R Q) u = hpair (fun i j => R i j) u +
      Complex.I * ∑ a, projectPeriods Q u a * conj (projectPeriods Q u a) := by
  simp only [hpair,period_apply,add_mul,Finset.sum_add_distrib]
  congr 1
  simp only [mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [projectPeriods,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,Complex.conj_ofReal]

theorem gram_energy {R : I₀ → I₀ → ℝ} (h : ∀ i j, R i j = R j i)
    (Q : Fin k → I₀ → ℝ) (u : E) :
    (hpair (periodMatrix R Q) u).im = ∑ a, Complex.normSq (projectPeriods Q u a) := by
  rw [period_pair,Complex.add_im,hpair_real h,zero_add,Complex.I_mul_im,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.mul_conj,Complex.ofReal_re]

def Independent (Q : Fin k → I₀ → ℝ) (T : I₀ → Z → ℂ) (p : Z) : Prop :=
  ∀ v, v ≠ 0 → ∃ a, projectPeriods Q (periodD T p v) a ≠ 0

def PeriodFrame (P T : I₀ → Z → ℂ) (p : Z) : Prop :=
  ∃ (R : I₀ → I₀ → ℝ) (k : ℕ) (Q : Fin k → I₀ → ℝ),
    (∀ i j, R i j = R j i) ∧ Independent Q T p ∧
      PeriodRelation P T p (periodMatrix R Q)

theorem framed_isotropic {P T : I₀ → Z → ℂ} {U W : Set E}
    (h : ∀ p ∈ U ×ˢ W, PeriodFrame P T p) :
    Isotropic P T U W := by
  apply isotropic_of_periods
  intro p hp
  obtain ⟨R,k,Q,hR,_,he⟩ := h p hp
  exact ⟨_,period_symmetric hR Q,he⟩

theorem framed_positive {P T : I₀ → Z → ℂ} {p : Z}
    (h : PeriodFrame P T p) {u : E} (hu : u ≠ 0) :
    0 < (∑ j, periodD P p u j * conj (periodD T p u j)).im := by
  obtain ⟨R,k,Q,hR,hq,he⟩ := h
  rw [he]
  change 0 < (hpair (periodMatrix R Q) (periodD T p u)).im
  rw [gram_energy hR]
  obtain ⟨a,ha⟩ := hq u hu
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨a,Finset.mem_univ _,Complex.normSq_pos.mpr ha⟩


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
