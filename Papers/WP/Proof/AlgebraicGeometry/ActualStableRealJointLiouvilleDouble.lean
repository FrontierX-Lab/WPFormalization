import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuffStokes

/-! The two complex arguments on the real diagonal and the first holomorphic derivative. -/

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


variable {d : ℕ}
local notation "Dbl" => Model d × Model d
local notation "E" => RealModel d

def reflected (d : ℕ) : Model d →L[ℝ] Model d :=
  ContinuousLinearMap.pi fun i => Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

def diagonalMap (d : ℕ) : RealModel d →L[ℝ] Model d × Model d :=
  (complexify d).toContinuousLinearMap.prod
    ((reflected d).comp (complexify d).toContinuousLinearMap)

theorem diagonal_split (u : E) :
    diagonalMap d u - Complex.I • diagonalMap d (rotation d u) =
      (2 : ℂ) • (complexify d u,(0 : Model d)) := by
  have h : reflected d (Complex.I • complexify d u) =
      -Complex.I • reflected d (complexify d u) := by
    ext1 j
    change Complex.conjCLE (Complex.I * (complexify d u j)) =
      -Complex.I * Complex.conjCLE (complexify d u j)
    rw [Complex.conjCLE_apply,Complex.conjCLE_apply,map_mul,Complex.conj_I]
  apply Prod.ext
  · change complexify d u - Complex.I • complexify d (rotation d u) =
      (2 : ℂ) • complexify d u
    rw [complex_rotation,smul_smul,Complex.I_mul_I,neg_one_smul,two_smul,sub_neg_eq_add]
  change reflected d (complexify d u) - Complex.I • reflected d (complexify d (rotation d u))
      = (2 : ℂ) • (0 : Model d)
  rw [complex_rotation,h,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,sub_self,smul_zero]

def firstPart (A : Dbl → ℂ) (z u : E) :=
  fderiv ℂ A (diagonalMap d z) (complexify d u,0)

def realPart (A : Dbl → ℂ) (z : E) := (A (diagonalMap d z)).re

def imagPart (A : Dbl → ℂ) (z : E) := (A (diagonalMap d z)).im

variable {A : Model d × Model d → ℂ} {z : RealModel d}

theorem parts_smooth (h : ContDiffAt ℂ ∞ A (diagonalMap d z)) :
    ContDiffAt ℝ ∞ (realPart A) z ∧ ContDiffAt ℝ ∞ (imagPart A) z := by
  have ha := (h.restrict_scalars ℝ).comp z (diagonalMap d).contDiff.contDiffAt
  exact ⟨Complex.reCLM.contDiff.contDiffAt.comp z ha,
    Complex.imCLM.contDiff.contDiffAt.comp z ha⟩

theorem diagonal_first (h : DifferentiableAt ℂ A (diagonalMap d z)) (u : E) :
    dir u (realPart A) z + dir (rotation d u) (imagPart A) z =
      2 * (firstPart A z u).re := by
  let D := fderiv ℂ A (diagonalMap d z)
  have hd := (h.hasFDerivAt.restrictScalars ℝ).comp z (diagonalMap d).hasFDerivAt
  have hr := Complex.reCLM.hasFDerivAt.comp z hd
  have hi := Complex.imCLM.hasFDerivAt.comp z hd
  have h₁ : dir u (realPart A) z = (D (diagonalMap d u)).re :=
    congrArg (fun L : E →L[ℝ] ℝ => L u) hr.fderiv
  have h₂ : dir (rotation d u) (imagPart A) z = (D (diagonalMap d (rotation d u))).im :=
    congrArg (fun L : E →L[ℝ] ℝ => L (rotation d u)) hi.fderiv
  rw [h₁,h₂]
  have he := congrArg D (diagonal_split u)
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  simpa [D,firstPart] using congrArg Complex.re he

theorem diagonal_real (h : DifferentiableAt ℂ A (diagonalMap d z))
    (he : ∀ᶠ y in 𝓝 z, imagPart A y = 0) (u : E) :
    dir u (realPart A) z = 2 * (firstPart A z u).re := by
  have ht := diagonal_first h u
  have hh : imagPart A =ᶠ[𝓝 z] Function.const E (0 : ℝ) := he
  have hz : dir (rotation d u) (imagPart A) z = 0 := by
    unfold dir
    rw [hh.fderiv_eq,fderiv_const]
    rfl
  rwa [hz,add_zero] at ht


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
