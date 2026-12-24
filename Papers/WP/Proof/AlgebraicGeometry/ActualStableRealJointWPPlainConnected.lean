import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingMatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceConnected

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable (hr : 2 < 2 * g + n) {C D : Physical.Object g n}
  [Smooth C.prestable.projection] [Smooth D.prestable.projection]

open Physical.Holonomy.Goldman.Periods.Filling

open ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Topology.SurfaceMarkedPointMotion

theorem plain_connected (C : Physical.Object g n) [Smooth C.prestable.projection] :
    ConnectedSpace (punctured hr C) := by
  let _ := connected hr C
  have h := preconnected_open_diff_finite Set.univ isOpen_univ
    isPreconnected_univ _ (Set.finite_range (marked hr (C := C)))
  rw [Set.sdiff_eq,Set.univ_inter] at h
  exact isConnected_iff_connectedSpace.mp ⟨(dense_punctured hr C).nonempty,h⟩

theorem plain_constant {I : Type} (f : punctured hr C → I)
    (h : ∀ a : ℂ → punctured hr C, ∀ z, Brody.Plot (fun w => (a w).val.point) z →
      ∀ᶠ w in 𝓝 z, f (a w) = f (a z)) (x y : punctured hr C) : f x = f y := by
  classical
  let _ := plain_connected hr C
  suffices hl : IsLocallyConstant f from hl.apply_eq_of_preconnectedSpace x y
  intro U
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  let A := (covered hr C p.val).choose
  have ha : A.inner p.val.point := (covered hr C p.val).choose_spec
  let c := diskChart hr C A
  have hx : p.val ∈ c.source := ha
  let a := fun z => if h : c.symm z ∈ punctured hr C then
    (⟨c.symm z,h⟩ : punctured hr C) else p
  have he : ∀ᶠ z in 𝓝 (c p), (a z).val = c.symm z := by
    have hp : c.symm (c p) ∈ punctured hr C := (c.left_inv hx).symm ▸ p.property
    filter_upwards [(c.continuousAt_symm (c.map_source hx)).eventually
      ((punctured hr C).isOpen.eventually_mem hp)] with z hz
    change c.symm z ∈ punctured hr C at hz
    rw [show a z = ⟨c.symm z,hz⟩ from dite_eq_left hz]
  have hg : Brody.Plot (fun w => (a w).val.point) (c p) := by
    obtain ⟨T,hT,j,b,hb,hj⟩ := plot_param hr A (coordinate_spec hr A ha).1
    refine ⟨T,hT,j,b,hb,?_⟩
    filter_upwards [he,hj] with w hw hw'
    rw [hw]
    exact hw'
  have hc : ContinuousAt (fun t : punctured hr C => c t) p :=
    (c.continuousAt hx).comp continuous_subtype_val.continuousAt
  have h₁ : a (c p) = p := Subtype.ext (he.self_of_nhds.trans (c.left_inv hx))
  filter_upwards [hc.eventually he,hc.eventually (h a (c p) hg),
    continuous_subtype_val.continuousAt.eventually (c.open_source.eventually_mem hx)]
    with t ht ht' ht''
  have h₂ : a (c t) = t := Subtype.ext (ht.trans (c.left_inv ht''))
  rw [h₁,h₂] at ht'
  exact Set.mem_preimage.mpr (ht'.symm ▸ (show f p ∈ U from hp))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
