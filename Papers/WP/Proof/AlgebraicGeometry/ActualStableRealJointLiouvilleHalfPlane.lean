import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDeveloping

/-! The full curvature statement from holomorphic developing coordinates on each fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)

local notation "a₀" => ver E 1
local notation "b₀" => ver E Complex.I
local notation "Z" => (ver E 1, ver E Complex.I)
variable {C} (A : Curvature C)



variable {g : E × ℂ → ℂ} {p : E × ℂ}

theorem vertical_rd (hs : SmoothAt g p)
    (h : DifferentiableAt ℂ (fun z => g (p.1, z)) p.2) (w : ℂ) :
    rd (ver E w) g p = w * deriv (fun z => g (p.1, z)) p.2 := by
  have hd := ((hs.differentiableAt (by simp)).hasFDerivAt).comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  have he := hd.unique (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L w) he

theorem vertical_hol (hs : SmoothAt g p)
    (h : DifferentiableAt ℂ (fun z => g (p.1, z)) p.2) :
    dz (mirror Z) g p = 0 ∧ dz Z g p = deriv (fun z => g (p.1, z)) p.2 := by
  have h₁ := vertical_rd hs h 1
  have h₂ := vertical_rd hs h Complex.I
  have h₃ : rd (-ver E Complex.I) g p = -rd (ver E Complex.I) g p := map_neg _ _
  simp only [mirror,dz,h₁,h₂,h₃]
  constructor
  · linear_combination (deriv (fun z => g (p.1, z)) p.2 / 2) * Complex.I_sq
  · linear_combination -(deriv (fun z => g (p.1, z)) p.2 / 2) * Complex.I_sq

def HalfPlaneMetric (φ : E × ℂ → ℝ) (p : E × ℂ) : Prop :=
  ∃ g : E × ℂ → ℂ, ∀ᶠ y in 𝓝 p, SmoothAt g y ∧ 0 < (g y).im ∧
    DifferentiableAt ℂ (fun z => g (y.1, z)) y.2 ∧
    2 * Real.exp (φ y) * (g y).im ^ 2 =
      Complex.normSq (deriv (fun z => g (y.1, z)) y.2)

theorem hyperbolic_chart {φ : E × ℂ → ℝ} (hs : ContDiff ℝ ∞ φ)
    (h : HalfPlaneMetric φ p) : Equation Z (asComplex φ) p := by
  obtain ⟨g,hg⟩ := h
  apply liouville_of_developing hs
  refine ⟨g,?_⟩
  filter_upwards [hg] with y hy
  obtain ⟨hs,hi,hz,hd⟩ := hy
  obtain ⟨h₁,h₂⟩ := vertical_hol hs hz
  exact ⟨hs,hi,h₁,h₂.symm ▸ hd⟩

theorem hyperbolic_of_half_plane {φ : ι → E × ℂ → ℝ} (hs : ∀ i, ContDiff ℝ ∞ (φ i))
    (h : ∀ i z, locus C i z → HalfPlaneMetric (φ i) (x, z))
    (he : ∀ i z, locus C i z → ∀ u v,
      coefficients (A.form i) u v (x, z) = -hessian (product J) (φ i) u v (x, z)) :
    Hyperbolic A φ :=
  ⟨hs,fun i z hz => ⟨hyperbolic_chart (hs i) (h i z hz),he i z hz⟩⟩

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
