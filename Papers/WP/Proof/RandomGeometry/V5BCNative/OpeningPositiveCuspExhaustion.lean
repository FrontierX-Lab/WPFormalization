import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveCoreTopology
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.ParabolicPowers

/-! The occupied genus, cusp and boundary rank leaves no place for a
new primitive parabolic on the same actual opened surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.CoreEndsDictionary
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening WP.V5.DenseGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativePantsCatalogue
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

/-- All actual primitive parabolic classes of the positive fold are
exactly its retained old cusp labels. -/
theorem actual_opening_retained_cusp_classes_surjective (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    Function.Surjective (actualOpeningRetainedCuspClass t R d hd.le) := by
  have hCore := actual_positive_opening_core_topology t R hd
  dsimp only at hCore
  let : Finite (ParabolicCuspClass (openingFoldCoherentLift R.geometry.atlas d hd.le).group) :=
    hCore.2.1
  let : Fintype (ParabolicCuspClass (openingFoldCoherentLift R.geometry.atlas d hd.le).group) :=
    Fintype.ofFinite _
  apply ((Fintype.bijective_iff_injective_and_card
    (actualOpeningRetainedCuspClass t R d hd.le)).mpr ⟨
      actual_opening_retained_cusp_classes_injective t R d hd.le,?_⟩).2
  rw [Fintype.card_fin,←Nat.card_eq_fintype_card]
  exact hCore.2.2.1.symm

/-- The canonical positive representation creates no new parabolic
conjugacy class. Every new parabolic is an original retained peripheral
power, as witnessed on the actual coherent finite fold lift. -/
theorem actual_positive_opening_parabolic_was_old (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d)
    (b : Deck (openingOldReference R).val)
    (hb : IsParabolicPSL ((openingFoldRepresentation R d hd.le).hom b)) :
    IsParabolicPSL (b : PSL2) := by
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
  let l := openingFoldCoherentLift R.geometry.atlas d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let e' := openingDeckMarking R.geometry.atlas (H:=R.geometry.holonomy) d hd.le
  let e := e'.trans l.equivalence.symm
  let β := e b
  have hP : IsParabolicPSL (l.equivalence β : PSL2) := by
    change IsParabolicPSL (l.equivalence (l.equivalence.symm (e' b)) : PSL2)
    rw [MulEquiv.apply_symm_apply]
    exact hb
  have hβ0 : β ≠ 1 := by
    intro h
    apply parabolic_deck_ne_one Γ _ hP
    rw [h,map_one]
  obtain ⟨δ,m,hm,hPow,hδ,hPrimitive,_⟩ := exists_actual_parabolic_root l.group β hβ0
    ((lift_parabolic_iff Γ l β hβ0).mp hP)
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hδ0 : δ ≠ 1 := by
    intro h
    exact hβ0 (by rw [hPow,h,one_pow])
  let δ' : primitiveParabolics l.group := ⟨δ,hδ0,hδ,hPrimitive⟩
  obtain ⟨i,hi⟩ := actual_opening_retained_cusp_classes_surjective t R hd
    (Quotient.mk _ δ')
  let g := R.cusps.peripheral.generator i.succ
  have hBack : b = (e.symm δ)^m := by
    simpa only [map_pow,e.symm_apply_apply,β] using congrArg e.symm hPow
  obtain ⟨c,hc | hc⟩ := (parabolicCuspClass_eq_iff l.group
    (actualOpeningRetainedPrimitive t R d hd.le i) δ').mp hi
  · dsimp only [actualOpeningRetainedPrimitive,δ'] at hc
    change δ = c * e g * c⁻¹ at hc
    have hEq : e.symm δ = e.symm c * g * (e.symm c)⁻¹ := by
      simpa only [map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm hc
    refine (R.cusps.peripheral.complete b).mpr ⟨i.succ,e.symm c,m,hmZ,?_⟩
    rw [hBack,hEq,zpow_natCast]
    exact (map_pow (MulAut.conj (e.symm c)) g m).symm
  · dsimp only [actualOpeningRetainedPrimitive,δ'] at hc
    change δ = c * (e g)⁻¹ * c⁻¹ at hc
    have hEq : e.symm δ = e.symm c * g⁻¹ * (e.symm c)⁻¹ := by
      simpa only [map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm hc
    refine (R.cusps.peripheral.complete b).mpr ⟨i.succ,e.symm c,-(m : ℤ),neg_ne_zero.mpr hmZ,?_⟩
    rw [hBack,hEq,zpow_neg,zpow_natCast,←inv_pow]
    exact (map_pow (MulAut.conj (e.symm c)) g⁻¹ m).symm

/-- All mixed-slice predicates on the fixed actual positive
representation now follow from the genuine geometric marking. -/
theorem actual_opening_mixed_admissible_iff_marking (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) {L : ℝ} (hL : 0 < L) :
    let ρ := openingFoldRepresentation R (openingStrength L) (openingStrength_pos hL).le
    BorderedWP.MixedAdmissible R.cusps.peripheral (oneBoundaryLengths (t.val.1.numLeaves+2) L) ρ ↔
      HasGeometricMarking (openingOldReference R) ρ := by
  have h := actual_opening_mixed_admissible_iff_marking_and_no_accidental t R hL
  dsimp only at h ⊢
  rw [h]
  exact ⟨And.left,fun hg => ⟨hg,actual_positive_opening_parabolic_was_old t R (openingStrength_pos hL)⟩⟩

end WP.V5.Brownian.BC.OpeningHead
