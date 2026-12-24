import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreHyperbolic

/-! Naturality on algebraic disk overlaps, allowing different choices of uniformization. -/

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

omit [Smooth C.prestable.projection] [Smooth C'.prestable.projection] in
theorem disk_deriv (E : Disk C.prestable.projection) (hz : z ∈ D.overlap E) :
    deriv (D.transfer E) z ≠ 0 := by
  have he : (E.transfer D) ∘ (D.transfer E) =ᶠ[𝓝 z] id :=
    (D.overlap_open E).eventually_mem hz |>.mono fun _ h => (D.reverse E h).2
  have hd := (D.transfer_analytic E hz).differentiableAt
  have ht := (E.transfer_analytic D (D.reverse E hz).1).differentiableAt
  have h := he.deriv_eq
  rw [deriv_comp z ht hd, deriv_id] at h
  exact right_ne_zero_of_mul (h.trans_ne one_ne_zero)

theorem hyperbolic_change (b : C' ⟶ C) (hz : z ∈ D.overlap (E.along b))
    (ho : ∀ i, E.point (D.transfer (E.along b) z) ≠ C'.prestable.marks i) :
    Real.exp (hyperbolicLog hr U D z) =
      Real.exp (hyperbolicLog hr V E (D.transfer (E.along b) z)) *
        Complex.normSq (deriv (D.transfer (E.along b)) z) := by
  let e := (develop hr V C').symm.trans ((analyticTransport hr b).trans (develop hr U C))
  have hm (i : Fin n) : e (markedCentre (V C').choose i) = markedCentre (U C).choose i := by
    change develop hr U C (transport hr b ((develop hr V C').symm _)) = _
    rw [← develop_mark hr V, Diffeomorph.symm_apply_apply, transport_marked, develop_mark]
  have hm' (i : Fin n) : e.symm (markedCentre (U C).choose i) = markedCentre (V C').choose i :=
    e.symm_apply_eq.mpr (hm i).symm
  have h₁ := (D.moves (E.along b) hz).1
  refine area_change e (old_points (V C').choose e hm) (old_points (U C).choose e.symm hm')
    (uniformized_disk hr (develop hr V C') E h₁)
    (hyperbolic_ordinary hr V E h₁ ho) (D.transfer_analytic (E.along b) hz)
    (disk_deriv D (E.along b) hz) ?_
  filter_upwards [(D.overlap_open (E.along b)).eventually_mem hz] with w hw
  obtain ⟨ha, he⟩ := D.moves (E.along b) hw
  let t := D.transfer (E.along b) w
  change develop hr U C (parametrization hr D w) =
    develop hr U C (transport hr b
      ((develop hr V C').symm (develop hr V C' (parametrization hr E t))))
  rw [Diffeomorph.symm_apply_apply, transport_eq hr b E ha]
  apply congrArg
  exact Surface.ext ((param_point hr D hw.1).trans (he.trans
    (param_point hr (E.along b) ha).symm))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
