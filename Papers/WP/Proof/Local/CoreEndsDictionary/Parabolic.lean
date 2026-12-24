import Papers.WP.Proof.Local.CoreEndsDictionary.LegacyInstances
import Papers.WP.Proof.Local.CoreSL.ReferenceBoundary
import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Geometry.ActualParabolicCuspClasses

/-! The actual primitive cusp class dictionary preserves BOTH SL parabolic
trace signs. No globally positive peripheral lift is assumed. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEndsDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Stage1.CoherentLift WP.V5.Local.BasedCarrier WP.V5.Local.CuspLabels

variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))

/-- In a coherent lift a scalar matrix cannot represent a nonidentity deck
element. This uses the actual PSL quotient kernel, not a false free preimage. -/
lemma lift_nonscalar (a : l.group) (ha : a ≠ 1) :
    (a : SL(2,ℝ)).val ∉ range (Matrix.scalar (Fin 2)) := by
  rintro ⟨r,hr⟩
  have hc : (a : SL(2,ℝ)) ∈ Subgroup.center SL(2,ℝ) := by
    apply Subgroup.mem_center_iff.mpr
    intro b
    apply Subtype.ext
    simpa only [Matrix.SpecialLinearGroup.coe_mul,←hr] using
      (Matrix.scalar_commute (n := Fin 2) r (Commute.all r) b.val).symm.eq
  have he : (QuotientGroup.mk (a : SL(2,ℝ)) : PSL2)=1 := (QuotientGroup.eq_one_iff _).mpr hc
  apply ha
  apply l.equivalence.injective
  rw [map_one]
  apply Subtype.ext
  rw [←l.projects]
  exact he

lemma lift_matrix_parabolic (a : l.group) (ha : a ≠ 1)
    (ht : |Matrix.trace (a : SL(2,ℝ)).val|=2) : (a : SL(2,ℝ)).val.IsParabolic := by
  refine ⟨lift_nonscalar Gamma l a ha,?_⟩
  have hs : (Matrix.trace (a : SL(2,ℝ)).val)^2=4 := by
    nlinarith [sq_abs (Matrix.trace (a : SL(2,ℝ)).val)]
  simpa only [Matrix.discr_fin_two,(a : SL(2,ℝ)).property,mul_one] using sub_eq_zero.mpr hs

/-- For nonidentity elements the actual PSL definition agrees with the
absolute-trace condition in the native SL cusp catalog, including trace -2. -/
lemma lift_parabolic_iff (a : l.group) (ha : a ≠ 1) :
    IsParabolicPSL (l.equivalence a : PSL2) ↔ |Matrix.trace (a : SL(2,ℝ)).val|=2 := by
  constructor
  · intro hp
    have hne : l.equivalence a ≠ 1 := by simpa only [map_one] using fun he => ha (l.equivalence.injective he)
    have hle := WP.V5.Local.ParabolicCut.nonidentity_trace_ge_two Gamma (l.equivalence a) hne
      (a : SL(2,ℝ)) (l.projects a)
    have hge : |Matrix.trace (a : SL(2,ℝ)).val| ≤ 2 := by
      apply le_of_not_gt
      intro hgt
      apply parabolic_not_axial hp
      rw [←l.projects]
      exact (isAxial_mk_iff _).mpr hgt
    exact le_antisymm hge hle
  · intro ht
    exact ⟨a,l.projects a,lift_matrix_parabolic Gamma l a ha ht⟩

end WP.V5.Local.CoreEndsDictionary
