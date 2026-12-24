import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPolarized

/-! A symmetric period matrix gives isotropic complex length and twist variations. -/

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

def coupled (K : I₀ → I₀ → ℂ) (u : E) (i : I₀) := ∑ j, K i j * u j

def hpair (K : I₀ → I₀ → ℂ) (u : E) := ∑ i, coupled K u i * conj (u i)

def projectPeriods (Q : Fin k → I₀ → ℝ) (u : E) (a : Fin k) :=
  ∑ j, (Q a j : ℂ) * u j

def periodMatrix (R : I₀ → I₀ → ℝ) (Q : Fin k → I₀ → ℝ) (i j : I₀) :=
  (R i j : ℂ) + Complex.I * ∑ a, (Q a i : ℂ) * Q a j

theorem coupled_symmetry {K : I₀ → I₀ → ℂ} (h : ∀ i j, K i j = K j i) (u v : E) :
    (∑ i, coupled K u i * v i) = ∑ i, coupled K v i * u i := by
  simp only [coupled,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h j i]
  ring

theorem period_symmetric {R : I₀ → I₀ → ℝ} (h : ∀ i j, R i j = R j i)
    (Q : Fin k → I₀ → ℝ) (i j : I₀) : periodMatrix R Q i j = periodMatrix R Q j i := by
  simp only [periodMatrix,h i j]
  exact congrArg (fun z : ℂ => (R j i : ℂ) + Complex.I * z)
    (Finset.sum_congr rfl fun a _ => mul_comm _ _)

def periodD (T : I₀ → Z → ℂ) (p : Z) (v : E) (j : I₀) :=
  fderiv ℂ (T j) p (v,0)

def PeriodRelation (P T : I₀ → Z → ℂ) (p : Z) (K : I₀ → I₀ → ℂ) : Prop :=
  ∀ u, periodD P p u = coupled K (periodD T p u)

theorem isotropic_of_periods {P T : I₀ → Z → ℂ} {U W : Set E}
    (h : ∀ p ∈ U ×ˢ W, ∃ K, (∀ i j, K i j = K j i) ∧ PeriodRelation P T p K) :
    Isotropic P T U W := by
  intro p hp u v
  obtain ⟨K,hK,he⟩ := h p hp
  change (∑ j, (periodD P p u j * periodD T p v j - periodD P p v j * periodD T p u j)) = 0
  rw [he,he,Finset.sum_sub_distrib,coupled_symmetry hK,sub_self]

theorem hpair_real {R : I₀ → I₀ → ℝ} (h : ∀ i j, R i j = R j i) (u : E) :
    (hpair (fun i j => R i j) u).im = 0 := by
  let K := fun i j => (R i j : ℂ)
  have hc : conj (hpair K u) = hpair K u := by
    simp only [hpair,coupled,K,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    exact coupled_symmetry (K := K) (fun i j => congrArg Complex.ofReal (h i j))
      (fun i => conj (u i)) u
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  change (hpair K u).im = 0
  linarith


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
