import Papers.WP.Proof.Local.WeilPetersson.ActualParabolicOrientation
import Papers.WP.Proof.Geometry.UnipotentCentralizer

/-! A Borel choice of a unit frame on the positive projective parabolic class. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.WPSource.UnitFrame

open WP.V5.Local WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "U" => unipotent 1

private def base (P : SL(2, ℝ)) : PSL2 := q (P * U * P⁻¹)
private def zero : Set SL(2, ℝ) := {P | (P⁻¹ • UpperHalfPlane.I).re = 0}

private theorem base_continuous : Continuous base := by
  apply QuotientGroup.continuous_mk.comp
  exact (continuous_id.mul continuous_const).mul continuous_inv

private theorem zero_closed : IsClosed zero :=
  isClosed_eq (UpperHalfPlane.continuous_re.comp
    (continuous_inv.smul (continuous_const (y := UpperHalfPlane.I)))) continuous_const

private theorem inv_shift (s : ℝ) : (unipotent s)⁻¹ = unipotent (-s) := by
  apply Subtype.ext
  change Matrix.adjugate (unipotent s).val = (unipotent (-s)).val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two, unipotent]

private theorem normalize (P : SL(2, ℝ)) : ∃ R ∈ zero, base R = base P := by
  let s := (P⁻¹ • UpperHalfPlane.I).re
  refine ⟨P * unipotent s, ?_, ?_⟩
  · change (((P * unipotent s)⁻¹) • UpperHalfPlane.I).re = 0
    rw [mul_inv_rev, inv_shift, mul_smul, unipotent_smul, UpperHalfPlane.vadd_re]
    exact neg_add_cancel _
  · have h : unipotent s * U = U * unipotent s := by
      apply Subtype.ext
      change (unipotent s).val * (U).val = (U).val * (unipotent s).val
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two,
          unipotent, add_comm]
    unfold base
    rw [mul_inv_rev, mul_assoc P, h]
    congr 1
    group

private theorem unique {P R : SL(2, ℝ)} (hP : P ∈ zero) (hR : R ∈ zero)
    (he : base P = base R) : q P = q R := by
  have hr : P * U * P⁻¹ = R * U * R⁻¹ := by
    refine (sl_mk_eq_sign _ _ he).resolve_right ?_
    intro hn
    have ht := congrArg (fun x : SL(2, ℝ) => Matrix.trace x.val) hn
    change Matrix.trace (P * U * P⁻¹).val = Matrix.trace (-(R * U * R⁻¹).val) at ht
    rw [Matrix.trace_neg, trace_conjugate, trace_conjugate] at ht
    norm_num [unipotent, Matrix.trace, Fin.sum_univ_two] at ht
  have hc : Commute U (P⁻¹ * R) := by
    change U * (P⁻¹ * R) = (P⁻¹ * R) * U
    calc
      _ = P⁻¹ * (P * U * P⁻¹) * R := by group
      _ = _ := by rw [hr]; group
  obtain ⟨s, hs⟩ := signed_unipotent_of_commute 1 one_ne_zero _ hc
  have ht := congrArg UpperHalfPlane.re
    (signed_unipotent_action _ _ hs (R⁻¹ • UpperHalfPlane.I))
  change (P⁻¹ • UpperHalfPlane.I).re = 0 at hP
  change (R⁻¹ • UpperHalfPlane.I).re = 0 at hR
  rw [mul_smul, smul_inv_smul, UpperHalfPlane.vadd_re, hP, hR, add_zero] at ht
  subst s
  have hid : q (P⁻¹ * R) = 1 := by
    rcases hs with h | h
    · rw [h, unipotent_zero, map_one]
    · rw [h]
      exact (projective_class_neg_eq _).trans
        (show q (unipotent 0) = 1 by rw [unipotent_zero, map_one])
  rw [map_mul, map_inv, inv_mul_eq_one] at hid
  exact hid

private theorem base_image {D : Set SL(2, ℝ)} (hD : IsClosed D) :
    MeasurableSet (base '' D) := by
  let K := CompactExhaustion.choice SL(2, ℝ)
  have he : base '' D = ⋃ n : ℕ, base '' (K n ∩ D) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨n,hn⟩ := K.exists_mem y
      exact mem_iUnion.mpr ⟨n,y,⟨hn,hy⟩,rfl⟩
    · intro h
      obtain ⟨n,y,hy,heq⟩ := mem_iUnion.mp h
      exact ⟨y,hy.2,heq⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (((K.isCompact n).inter_right hD).image base_continuous).measurableSet

open scoped Classical in
private def select (g : PSL2) : PSL2 :=
  if h : g ∈ base '' zero then q h.choose else 1

private theorem select_on_zero {P : SL(2, ℝ)} (hP : P ∈ zero) :
    select (base P) = q P := by
  have h : base P ∈ base '' zero := ⟨P,hP,rfl⟩
  rw [select, dite_eq_left h]
  exact unique h.choose_spec.1 hP h.choose_spec.2

private theorem select_measurable : Measurable select := by
  apply measurable_of_isClosed
  intro D hD
  have he : select ⁻¹' D =
      base '' (zero ∩ (q ⁻¹' D)) ∪ ((base '' zero)ᶜ ∩ (fun _ : PSL2 => (1 : PSL2)) ⁻¹' D) := by
    ext g
    constructor
    · intro h
      by_cases hg : g ∈ base '' zero
      · obtain ⟨P,hP,rfl⟩ := hg
        rw [mem_preimage, select_on_zero hP] at h
        exact Or.inl ⟨P,⟨hP,h⟩,rfl⟩
      · rw [mem_preimage, select, dite_eq_right hg] at h
        exact Or.inr ⟨hg,h⟩
    · rintro (⟨P,⟨hP,h⟩,rfl⟩ | ⟨hg,h⟩)
      · rw [mem_preimage, select_on_zero hP]
        exact h
      · rw [mem_preimage, select, dite_eq_right (show g ∉ base '' zero from hg)]
        exact h
  rw [he]
  have hq : Continuous q := QuotientGroup.continuous_mk
  exact (base_image (zero_closed.inter (hD.preimage hq))).union
    ((base_image zero_closed).compl.inter (measurable_const hD.measurableSet))

/-- A fixed Borel section sends the unit translation to every positively
oriented primitive parabolic. No input atlas or local section is selected. -/
theorem exists_measurable_unit_frame :
    ∃ c : PSL2 → PSL2, Measurable c ∧ ∀ g : PSL2, PositiveParabolicPSL g →
      c g * q U * (c g)⁻¹ = g := by
  refine ⟨select, select_measurable, ?_⟩
  intro g hg
  obtain ⟨a,ha⟩ := isConj_iff.mp hg
  obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective a
  change q P = a at hP
  have h : base P = g := by
    unfold base
    rw [map_mul, map_mul, map_inv, hP]
    exact ha
  obtain ⟨R,hR,hr⟩ := normalize P
  rw [← h, ← hr, select_on_zero hR]
  unfold base
  rw [map_mul, map_mul, map_inv]

end WP.V5.Local.WPSource.UnitFrame
