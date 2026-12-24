import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalFourReturns
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedBendCut

/-! Classify every actual return orbit by its ordered topological type. -/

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

variable (hr : 1 < pantsDimension S.g S.n) {L : List ℝ} (B : BoundaryList S i L)

def returnKind (v : returnOrbits hS hd i σ) : Kind S.g L :=
  let e := (seedWord_mem v).choose
  cutKind hS hd i σ B e (bend_cut hS hd i σ hr e).some

theorem returnKind_eq (v : returnOrbits hS hd i σ) (e : (C₀).Bend)
    (he : (C₀).bendCode e ∈ v.val) (K : NeckCut S 2 ((C₀).bendCode e)) :
    returnKind hS hd i σ hr B v = cutKind hS hd i σ B e K := by
  rw [← seedWord_orbit v] at he
  obtain ⟨u,h⟩ := he
  let t := (seedWord_mem v).choose
  exact (return_iff hS hd i σ B t e _ K).mpr
    ⟨u,by rw [(seedWord_mem v).choose_spec]; exact h⟩

theorem returnKind_injective : Function.Injective (returnKind hS hd i σ hr B) := by
  intro u v h
  let e := (seedWord_mem u).choose
  let t := (seedWord_mem v).choose
  have he : (C₀).bendCode e = seedWord u := (seedWord_mem u).choose_spec
  have ht : (C₀).bendCode t = seedWord v := (seedWord_mem v).choose_spec
  have hk := (return_iff hS hd i σ B e t (bend_cut hS hd i σ hr e).some
    (bend_cut hS hd i σ hr t).some).mp h
  apply Subtype.ext
  rw [← seedWord_orbit u,← seedWord_orbit v,← he,← ht]
  exact (MulAction.orbit_eq_iff.mpr hk).symm

theorem returnKind_stable (v : returnOrbits hS hd i σ) :
    ¬ vacant (kindData S.g L (returnKind hS hd i σ hr B v)) :=
  realized_stable hS hd i σ B _ _

theorem returnKind_loop (v : returnOrbits hS hd i σ)
    (h : returnKind hS hd i σ hr B v = none) : 0 < S.g := by
  let e := (seedWord_mem v).choose
  let K := (bend_cut hS hd i σ hr e).some
  let P := K.star (bend_contacts hS hd i σ e K)
  change P.profile B = none at h
  have he : P.far 0 = P.far 1 := by
    by_contra hh
    simp [Star.profile,hh] at h
  have hk := P.one_outer 0 (by
    intro j
    fin_cases j
    · exact rfl
    exact he.symm)
  omega


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
