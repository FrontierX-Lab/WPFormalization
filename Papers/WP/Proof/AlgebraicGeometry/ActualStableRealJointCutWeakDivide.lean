import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakSectionLimit

/-! Normalize a finite weighted sum of closed angular forms on its positive locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


private theorem inverse_pair (q : E →L[ℝ] ℝ) (θ : Alt d 1) (u v : E) :
    realModelOneWedge q θ ![u, v] = q u * θ ![v] - q v * θ ![u] := by
  rw [realModelOneWedge_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  simp [h₀, h₁, sub_eq_add_neg]




def divideAngle (u : E → ℝ) (α : E → Alt d 1) (y : E) :=
  (u y)⁻¹ • α y

def divideBend (u : E → ℝ) (α : E → Alt d 1) (A : E → Alt d 2) (y : E) :=
  realModelOneWedge (fderiv ℝ (fun z => (u z)⁻¹) y) (α y) + (u y)⁻¹ • A y

theorem divide_pair {u : E → ℝ} {α : E → Alt d 1} {A : E → Alt d 2} {x : E}
    (hu : ContDiffAt ℝ 1 u x) (hp : u x ≠ 0) (h : Differentials α A x) :
    Differentials (divideAngle u α) (divideBend u α A) x :=
  h.smul (hu.inv hp)

theorem divide_turn {u : E → ℝ} {α : E → Alt d 1} {A : E → Alt d 2} {x τ : E}
    (hu : ContDiffAt ℝ 1 u x) (hp : u x ≠ 0) (hα : α x ![τ] = u x)
    (hτ : fderiv ℝ u x τ = 0) (hA : ∀ v, A x ![τ, v] = -fderiv ℝ u x v) :
    divideAngle u α x ![τ] = 1 ∧ ∀ v, divideBend u α A x ![τ, v] = 0 := by
  let g := fun y => (u y)⁻¹
  have he : g * u =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    (hu.continuousAt.eventually_ne hp).mono fun _ hy => inv_mul_cancel₀ hy
  have h (v) : fderiv ℝ g x v * u x + g x * fderiv ℝ u x v = 0 := by
    have hg : DifferentiableAt ℝ g x := (hu.inv hp).differentiableAt one_ne_zero
    have hw := DFunLike.congr_fun
      (((hg.hasFDerivAt.mul (hu.differentiableAt one_ne_zero).hasFDerivAt).fderiv.symm.trans
        he.fderiv_eq).trans (by simp : fderiv ℝ (fun _ : E => (1 : ℝ)) x = 0)) v
    simp at hw
    linarith
  constructor
  · rw [divideAngle,ContinuousAlternatingMap.smul_apply,hα,smul_eq_mul,inv_mul_cancel₀ hp]
  intro v
  rw [divideBend,ContinuousAlternatingMap.add_apply,inverse_pair,
    ContinuousAlternatingMap.smul_apply,hα,hA]
  have ht := h τ
  rw [hτ,mul_zero,add_zero] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right hp
  change fderiv ℝ g x τ * _ - fderiv ℝ g x v * u x + g x * _ = 0
  rw [hz]
  linarith [h v]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
