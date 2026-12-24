import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSmoothRepresentatives

/-! All allowable regularizations are smooth curvature forms plus global exact changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

abbrev Primitive (hr : 2 < 2 * g + n) := (charts hr).C.forms 1

def regular (L : Fin n → ℝ) (η : Primitive hr) : FormTwo hr :=
  smoothSlice hr L + ⟨(charts hr).C.differential 1 η,
    DFunLike.congr_fun ((charts hr).C.differential_comp_eq_zero 1) η⟩

def primitivePotential (η : Primitive hr) :
    LocalGaugePotential (charts hr).C ((charts hr).C.differential 1 η) 0 where
  localForm := η.val
  smooth := η.property.1
  derivative i _ hx := ((charts hr).C.differential_apply η i hx).symm
  changeLocal a x hx := by
    rw [Pi.zero_apply, Pi.zero_apply, add_zero]
    exact η.property.2.2 a x hx

def regularLaw (L : Fin n → ℝ) (η : Primitive hr) :
    SliceLaw hr (smoothCusp hr) (regular hr L η) L := by
  have h := (smoothSliceLaw hr L).add (primitivePotential hr η)
  rw [add_zero] at h
  unfold SliceLaw
  change LocalGaugePotential _
    ((smoothSlice hr L).val + (charts hr).C.differential 1 η - (smoothCusp hr).val) _
  rw [add_sub_right_comm]
  exact h

theorem regular_of_laws (L : Fin n → ℝ) (w Ω : FormTwo hr) (c : CuspLaw hr w)
    (s : SliceLaw hr w Ω L) : ∃ η, Ω = regular hr L η := by
  obtain ⟨u,hu⟩ := c.difference_exact (smoothCuspLaw hr)
  obtain ⟨v,hv⟩ := s.difference_exact (smoothSliceLaw hr L)
  refine ⟨u + v,Subtype.ext ?_⟩
  change Ω.val = (smoothSlice hr L).val + (charts hr).C.differential 1 (u + v)
  rw [map_add,hu,hv]
  abel

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
