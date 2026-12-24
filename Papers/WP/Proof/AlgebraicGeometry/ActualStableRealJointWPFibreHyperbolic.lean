import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreCovariance

/-! Intrinsic logarithmic hyperbolic coefficient on every algebraic disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped UpperHalfPlane Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable {C} {C' : StableMarkedCurveFamily G₀ g n} (a : C ⟶ C')


open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]
local notation "P₁" => actualWPPeripheral g n hr

open Physical.Holonomy.Goldman.Periods Physical.Liouville
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
variable (U V : UniformizesCurves hr)
    (D : Disk C.prestable.projection) (E : Disk C'.prestable.projection) {z : ℂ}

def develop (C : Physical.Object g n) [Smooth C.prestable.projection] :
    Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage (U C).choose) :=
  (U C).choose_spec.choose

theorem develop_mark (i : Fin n) :
    develop hr U C (marked hr i) = markedCentre (U C).choose i :=
  (U C).choose_spec.choose_spec i

def hyperbolicLog : ℂ → ℝ := areaLog (develop hr U C ∘ parametrization hr D)

theorem hyperbolic_ordinary (hz : z ∈ ball (0 : ℂ) D.r)
    (ho : ∀ i, D.point z ≠ C.prestable.marks i) :
    Ordinary _ (develop hr U C (parametrization hr D z)) := by
  apply (ordinary_iff (U C).choose).mpr
  intro i h
  rw [← develop_mark hr U i] at h
  have he := (develop hr U C).injective h
  exact ho i ((param_point hr D hz).symm.trans (congrArg Surface.point he))

theorem hyperbolic_regular (hz : z ∈ ball (0 : ℂ) D.r)
    (ho : ∀ i, D.point z ≠ C.prestable.marks i) :
    ∃ b, ∀ᶠ v in 𝓝 z, AnalyticAt ℂ b v ∧ deriv b v ≠ 0 ∧
      PullMetric (hyperbolicLog hr U D v) b v ∧ hyperbolicLog hr U D v = branchLog b v := by
  obtain ⟨b, hb⟩ := regular_area (uniformized_disk hr (develop hr U C) D hz)
    (hyperbolic_ordinary hr U D hz ho)
  exact ⟨b, hb.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

theorem hyperbolic_cusp (hz : z ∈ ball (0 : ℂ) D.r) (i : Fin n)
    (he : D.point z = C.prestable.marks i) : CompleteCusp (hyperbolicLog hr U D) z := by
  apply cusp_area (uniformized_disk hr (develop hr U C) D hz)
  intro ho
  apply (ordinary_iff (U C).choose).mp ho i
  rw [Function.comp_apply, ← develop_mark hr U i]
  exact congrArg _ (Surface.ext ((param_point hr D hz).trans he))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
