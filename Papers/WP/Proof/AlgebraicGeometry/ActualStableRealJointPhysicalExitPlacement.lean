import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalListMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingEdgeCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockRecursion

/-! Each positive destination admits exactly one orbit with an actual measured cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


open Leading.Fixed.Trinion

local notation "C₀" => census hS hd i σ

theorem targetLabel_injective : Function.Injective (targetLabel hS hd i σ) := by
  intro u v hv
  let e := (seedWord_mem u).choose
  let t := (seedWord_mem v).choose
  have he : (C₀).edgeCode e = seedWord u := (seedWord_mem u).choose_spec
  have ht : (C₀).edgeCode t = seedWord v := (seedWord_mem v).choose_spec
  have hl : (C₀).destination e = (C₀).destination t := congrArg Subtype.val hv
  have hm := (exit_iff hS hd i σ e t (edge_cut hS hd i σ e).some
    (edge_cut hS hd i σ t).some).mp hl
  apply Subtype.ext
  rw [← seedWord_orbit u,← seedWord_orbit v,← he,← ht]
  exact (MulAction.orbit_eq_iff.mpr hm).symm

theorem destinationFibre_eq (v : exitOrbits hS hd i σ) :
    destinationFibre hS hd i σ (targetLabel hS hd i σ v) =
      destinationMass hS hd i σ v := by
  unfold destinationFibre
  rw [tsum_eq_single (⟨v,rfl⟩ : {w // targetLabel hS hd i σ w = targetLabel hS hd i σ v})]
  intro w hw
  exact (hw (Subtype.ext (targetLabel_injective hS hd i σ w.property))).elim

theorem placement_at {L : List ℝ} (B : BoundaryList S i L) (j : Other L)
    (e : (C₀).Edge) (he : (C₀).destination e = (B.get j).val) :
    Nonempty (Placement S Leading.ray (exterior S.g j.val L) ((C₀).edgeCode e) Prod.snd) := by
  obtain ⟨U,hu⟩ := match_exit hS hd i σ B (Stock.compares S) e
    (edge_cut hS hd i σ e).some j he
  obtain ⟨K,P,hp,hh⟩ := exit_compare hS hd i σ B e U j he hu
  have ha := edge_root hS hd i σ e K
  have hb := second_label hS hd i σ e K
  have hv := based_at K ha (Or.inl (cusp K.b ⟨_,hb⟩)) (by decide)
  exact ExitSlices.placement ⟨K,P,hp,hh.piecewise hv ha⟩


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
