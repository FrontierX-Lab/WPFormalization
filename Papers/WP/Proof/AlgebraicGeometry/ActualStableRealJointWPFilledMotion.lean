import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledBranch

/-! Smoothness is tested in moving translates of old quotient charts only. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift


def InSource (G : SurfaceGroup) (q : Anchor G) (p : CompleteSurface G) : Prop :=
  p ∈ (chartAt ℂ (oldPoint (linearGroup G) q)).source

def Ordinary (G : SurfaceGroup) (p : CompleteSurface G) : Prop :=
  p ∈ Set.range (oldPoint (linearGroup G))

def Conformal (G : SurfaceGroup) (f : ℂ → CompleteSurface G) (z : ℂ) : Prop :=
  Immerses (linearGroup G) f z

variable {d : ℕ} (G : Model d → SurfaceGroup)
    (f : ∀ y, ℂ → CompleteSurface (G y))

local notation "B₀" => Model d

def InCharts (u : B₀ × ℂ) : Prop :=
  ∃ (q : ∀ y, Anchor (G y)) (A : ∀ y, linearGroup (G y)), ∀ᶠ v : B₀ × ℂ in 𝓝 u,
    InSource (G v.1) (q v.1) (f v.1 v.2) ∧
      SmoothAt (fun p : B₀ × ℂ => branch (G p.1) (q p.1) (A p.1) (f p.1 p.2)) v

theorem moving_branch {u : B₀ × ℂ} (h : InCharts G f u)
    (hi : ∀ᶠ v : B₀ × ℂ in 𝓝 u, Conformal (G v.1) (f v.1) v.2) :
    ∃ a : B₀ × ℂ → ℂ, ∀ᶠ v : B₀ × ℂ in 𝓝 u, RegularMap a v ∧
      Ordinary (G v.1) (f v.1 v.2) ∧
      ∃ w : ℍ, ↑w = a v ∧ projection (G v.1) w = read (G v.1) (f v.1 v.2) := by
  obtain ⟨q, A, ha⟩ := h
  let a := fun p : B₀ × ℂ => branch (G p.1) (q p.1) (A p.1) (f p.1 p.2)
  refine ⟨a, ?_⟩
  filter_upwards [ha, hi] with v hv hvi
  obtain ⟨w, hw, he, hp⟩ := branch_projects (G v.1) (p := f v.1 v.2)
    (q := q v.1) (A v.1) hv.1
  have hd : deriv (fibreMap a v) v.2 ≠ 0 := branch_derivative (G v.1)
    (f := f v.1) (z := v.2) (q := q v.1) (A v.1) hvi hv.1
  have hy : 0 < (a v).im := by rw [show a v = ↑w from hw.symm]; exact w.im_pos
  exact ⟨⟨hv.2, hy, differentiableAt_of_deriv_ne_zero hd, hd⟩, hp, w, hw, he⟩

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
