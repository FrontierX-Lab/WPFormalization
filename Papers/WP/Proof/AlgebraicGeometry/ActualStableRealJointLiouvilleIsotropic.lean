import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleRadial

/-! Isotropic horizontal slices make the complex length and twist one-form closed. -/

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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {l t : Fin m → E → ℂ} {p : E}

def canonicalForm (l t : Fin m → E → ℂ) (p : E) := ∑ j, l j p • fderiv ℂ (t j) p

theorem canonical_smooth (hl : ∀ j, ContDiffAt ℂ ∞ (l j) p)
    (ht : ∀ j, ContDiffAt ℂ ∞ (t j) p) : ContDiffAt ℂ ∞ (canonicalForm l t) p :=
  ContDiffAt.sum fun j _ => (hl j).smul ((ht j).fderiv_right (show ∞ + 1 ≤ ∞ by simp))

theorem canonical_apply (l t : Fin m → E → ℂ) (p u : E) :
    canonicalForm l t p u = ∑ j, l j p * fderiv ℂ (t j) p u := by
  simp only [canonicalForm,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]

theorem canonical_derivative (hl : ∀ j, ContDiffAt ℂ ∞ (l j) p)
    (ht : ∀ j, ContDiffAt ℂ ∞ (t j) p) (u v : E) :
    fderiv ℂ (canonicalForm l t) p u v =
    ∑ j, (l j p * fderiv ℂ (fderiv ℂ (t j)) p u v +
      fderiv ℂ (t j) p v * fderiv ℂ (l j) p u) := by
  let K := ContinuousLinearMap.apply ℂ ℂ v
  have h := K.hasFDerivAt.comp p ((canonical_smooth hl ht).differentiableAt (by simp)).hasFDerivAt
  have hd (j : Fin m) := K.hasFDerivAt.comp p (((ht j).fderiv_right
    (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hl j).differentiableAt (by simp)).hasFDerivAt.fun_mul (hd j)
  have he := h.unique (hs.congr_of_eventuallyEq
    (Eventually.of_forall fun q => canonical_apply l t q v))
  have hh := congrArg (fun D : E →L[ℂ] ℂ => D u) he
  simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul] at hh
  exact hh

theorem canonical_closed (hl : ∀ j, ContDiffAt ℂ ∞ (l j) p)
    (ht : ∀ j, ContDiffAt ℂ ∞ (t j) p) (u v : E)
    (hi : (∑ j, (fderiv ℂ (l j) p u * fderiv ℂ (t j) p v -
      fderiv ℂ (l j) p v * fderiv ℂ (t j) p u)) = 0) :
    fderiv ℂ (canonicalForm l t) p u v = fderiv ℂ (canonicalForm l t) p v u := by
  apply sub_eq_zero.mp
  rw [canonical_derivative hl ht,canonical_derivative hl ht,← Finset.sum_sub_distrib,← hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [(ht j).isSymmSndFDerivAt (by simp) u v]
  ring

variable {U W : Set E} {P T : Fin m → E × E → ℂ}

def horizontalForm (P T : Fin m → E × E → ℂ) (p : E × E) :=
  (canonicalForm P T p).comp (ContinuousLinearMap.inl ℂ E E)

def Isotropic (P T : Fin m → E × E → ℂ) (U W : Set E) : Prop :=
  ∀ p ∈ U ×ˢ W, ∀ u v, (∑ j,
    (fderiv ℂ (P j) p (u,0) * fderiv ℂ (T j) p (v,0) -
      fderiv ℂ (P j) p (v,0) * fderiv ℂ (T j) p (u,0))) = 0

theorem horizontal_smooth {q : E × E} (hp : ∀ j, ContDiffAt ℂ ∞ (P j) q)
    (ht : ∀ j, ContDiffAt ℂ ∞ (T j) q) : ContDiffAt ℂ ∞ (horizontalForm P T) q :=
  (canonical_smooth hp ht).clm_comp contDiffAt_const

theorem horizontal_derivative {z y : E} (hp : ∀ j, ContDiffAt ℂ ∞ (P j) (z, y))
    (ht : ∀ j, ContDiffAt ℂ ∞ (T j) (z, y)) (u v : E) :
    fderiv ℂ (fun x => horizontalForm P T (x,y)) z u v =
      fderiv ℂ (canonicalForm P T) (z, y) (u,0) (v,0) := by
  let A := ContinuousLinearMap.inl ℂ E E
  let B := (ContinuousLinearMap.compL ℂ E (E × E) ℂ).flip A
  have hd := (canonical_smooth hp ht).differentiableAt (by simp)
  have he := B.hasFDerivAt.comp (z, y) hd.hasFDerivAt
  have hh := he.comp z (f := fun q => (q,y)) (hasFDerivAt_prodMk_left z y)
  exact congrArg (fun D : E →L[ℂ] E →L[ℂ] ℂ => D u v) hh.fderiv

theorem slices_closed (hp : ∀ p ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (P j) p)
    (ht : ∀ p ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (T j) p) (hi : Isotropic P T U W) :
    ClosedSlices (horizontalForm P T) U W := by
  intro y hy z hz u v
  have h₁ := hp (z, y) ⟨hz,hy⟩
  have h₂ := ht (z, y) ⟨hz,hy⟩
  rw [horizontal_derivative h₁ h₂,horizontal_derivative h₁ h₂]
  exact canonical_closed h₁ h₂ (u,0) (v,0) (hi _ ⟨hz,hy⟩ u v)


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
