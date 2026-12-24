import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FNCuffCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SymplecticCoordinateVolume

/-! A chart transition commuting with common twist translations induces
a measurable equivalence on the remaining length and twist coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open WP.V5.Local.FN WP.V5.Local.Statements

namespace WP.V5.BoundaryRelabelProposal

/-- Extend the actual positive-coordinate transition as the identity on
the complement, in the measurable equivalence of that full space. -/
def measurableCoordinateExtension {g n : ℕ}
    (f : PositiveFNDomain g n ≃ᵐ PositiveFNDomain g n) :
    FNCoordinateSpace g n ≃ᵐ FNCoordinateSpace g n := by
  classical
  let Q := MeasurableEquiv.sumCompl (fnPositiveCone_open g n).measurableSet
  exact (Q.symm.trans (f.sumCongr (MeasurableEquiv.refl _))).trans Q

theorem measurableCoordinateExtension_apply {g n : ℕ}
    (f : PositiveFNDomain g n ≃ᵐ PositiveFNDomain g n) (x : FNCoordinateSpace g n) :
    measurableCoordinateExtension f x = coordinateMapExtend f x := by
  classical
  let Q := MeasurableEquiv.sumCompl (fnPositiveCone_open g n).measurableSet
  change Q ((f.sumCongr (MeasurableEquiv.refl _)) (Q.symm x)) =
    coordinateMapExtend f x
  by_cases hx : x ∈ fnPositiveCone g n
  · have h : Q.symm x = Sum.inl ⟨x,hx⟩ :=
      Q.symm_apply_eq.mpr rfl
    rw [h,coordinateMapExtend,dite_eq_left hx]
    rfl
  · have h : Q.symm x = Sum.inr ⟨x,hx⟩ :=
      Q.symm_apply_eq.mpr rfl
    rw [h,coordinateMapExtend,dite_eq_right hx]
    rfl

/-- Extend the actual positive-coordinate transition as the identity on
the complement, in the measurable equivalence of that full space. -/
def coordinateExtendMeasurableEquiv {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n) :
    FNCoordinateSpace g n ≃ᵐ FNCoordinateSpace g n :=
  measurableCoordinateExtension f.toMeasurableEquiv

theorem coordinateExtendMeasurableEquiv_apply {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n) (x : FNCoordinateSpace g n) :
    coordinateExtendMeasurableEquiv f x = coordinateExtend f x :=
  measurableCoordinateExtension_apply f.toMeasurableEquiv x

/-- Taking the first coordinates after setting the common twists to zero
gives the actual measurable base equivalence. -/
def commonTwistBaseEquiv
    {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [AddGroup G] [MeasurableSpace G]
    (E : X × G ≃ᵐ Y × G)
    (hCov : ∀ x s t, E (x,s+t) = ((E (x,s)).1,(E (x,s)).2+t)) : X ≃ᵐ Y where
  toFun x := (E (x,0)).1
  invFun y := (E.symm (y,0)).1
  left_inv x := by
    let k := (E (x,0)).2
    have he := hCov x 0 (-k)
    rw [zero_add,show (E (x,0)).2 + -k = 0 from add_neg_cancel k] at he
    have h := E.symm_apply_eq.mpr he.symm
    exact congrArg Prod.fst h
  right_inv y := by
    let p := E.symm (y,0)
    have h := hCov p.1 0 p.2
    rw [zero_add,Prod.mk.eta,E.apply_symm_apply] at h
    exact (congrArg Prod.fst h).symm
  measurable_toFun := (E.measurable.comp (measurable_id.prodMk measurable_const)).fst
  measurable_invFun := (E.symm.measurable.comp (measurable_id.prodMk measurable_const)).fst

#print axioms measurableCoordinateExtension_apply
#print axioms coordinateExtendMeasurableEquiv_apply
#print axioms commonTwistBaseEquiv

end WP.V5.BoundaryRelabelProposal
