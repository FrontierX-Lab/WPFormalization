import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginLabelTransport
import Papers.WP.Proof.Local.CuspLabels.Axial

/-! The distinguished opened cusp becomes axial, and every other
actual old peripheral remains parabolic. This isolates the exclusion
of accidental new parabolics on the actual fixed representation. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.CuspLabels
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening WP.V5.DenseGeometry
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

private theorem axial_zpow_of_ne_zero {g : PSL2} (hg : IsAxial g) (m : ℤ)
    (hm : m ≠ 0) : IsAxial (g^m) := by
  obtain ⟨a,ha,P,hP,hPeriod⟩ := hg
  have hNat (n : ℕ) : ∀ t, g^n • a t = a (t + (n:ℝ)*P) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      rw [pow_succ,mul_smul,hPeriod,ih,Nat.cast_succ]
      congr 1
      ring
  have hPos (n : ℤ) (hn : 0 < n) : IsAxial (g^n) := by
    lift n to ℕ using hn.le
    have hReal : (0:ℝ) < n := by exact_mod_cast hn
    refine ⟨a,ha,(n:ℝ)*P,mul_pos hReal hP,?_⟩
    simpa only [zpow_natCast] using hNat n
  rcases lt_or_gt_of_ne hm with hm|hm
  · have h := isAxial_inv (hPos (-m) (neg_pos.mpr hm))
    simpa only [zpow_neg,inv_inv] using h
  · exact hPos m hm

private theorem actual_opening_target_axial {t : FiniteTree} (R : FiniteRealization t)
    {L : ℝ} (hL : 0 < L) :
    IsAxial ((openingFoldRepresentation R (openingStrength L)
      (openingStrength_pos hL).le).hom (R.cusps.peripheral.generator 0)) :=
  (actual_opening_target_label_axial_length R hL).1

/-- At positive waist length, the original target class and its nonzero
powers can never contribute an accidental target parabolic. -/
theorem actual_positive_opening_target_orbit_axial {t : FiniteTree} (R : FiniteRealization t)
    {L : ℝ} (hL : 0 < L) (a : Deck (openingOldReference R).val)
    (m : ℤ) (hm : m ≠ 0) :
    let ρ := openingFoldRepresentation R (openingStrength L) (openingStrength_pos hL).le
    IsAxial (ρ.hom (a * (R.cusps.peripheral.generator 0)^m * a⁻¹)) := by
  intro ρ
  rw [map_mul,map_mul,map_zpow,map_inv]
  exact isAxial_conjugate (axial_zpow_of_ne_zero (actual_opening_target_axial R hL) m hm) _

/-- In the genuinely opened representation the only remaining cusp
condition is exclusion of accidental new parabolics. Both the retained
and the opened old peripheral orbits have been classified. -/
theorem actual_opening_mixed_admissible_iff_marking_and_no_accidental
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {L : ℝ} (hL : 0 < L) :
    let ρ := openingFoldRepresentation R (openingStrength L) (openingStrength_pos hL).le
    BorderedWP.MixedAdmissible R.cusps.peripheral (oneBoundaryLengths (t.val.1.numLeaves+2) L) ρ ↔
      HasGeometricMarking (openingOldReference R) ρ ∧
        ∀ b : Deck (openingOldReference R).val, IsParabolicPSL (ρ.hom b) →
          IsParabolicPSL (b:PSL2) := by
  let d := openingStrength L
  let hd := (openingStrength_pos hL).le
  let ρ := openingFoldRepresentation R d hd
  let P := R.cusps.peripheral
  let Z := oneBoundaryLengths (t.val.1.numLeaves+2) L
  change BorderedWP.MixedAdmissible P Z ρ ↔ _
  have hMixed := openingFoldRepresentation_mixed_admissible_iff R hL
  dsimp only at hMixed
  rw [hMixed]
  change (_ ∧ (∀ b : Deck (openingOldReference R).val, IsParabolicPSL (ρ.hom b) ↔
    ∃ (i : Fin (t.val.1.numLeaves+2)) (a : Deck (openingOldReference R).val) (m : ℤ),
      Z i = 0 ∧ m ≠ 0 ∧ b = a * (P.generator i)^m * a⁻¹)) ↔ _
  have hZ (i : Fin (t.val.1.numLeaves+2)) : Z i = 0 ↔ i ≠ 0 := by
    have he : i.val = 0 ↔ i = 0 := by
      constructor
      · intro h
        apply Fin.ext
        simpa only [Fin.val_zero] using h
      · rintro rfl
        rfl
    simp [Z,oneBoundaryLengths,he,hL.ne']
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro hFull b hb
    obtain ⟨i,a,m,_,hm,hbEq⟩ := (hFull b).mp hb
    exact (P.complete b).mpr ⟨i,a,m,hm,hbEq⟩
  · intro hNo b
    constructor
    · intro hb
      obtain ⟨i,a,m,hm,hbEq⟩ := (P.complete b).mp (hNo b hb)
      refine ⟨i,a,m,(hZ i).mpr ?_,hm,hbEq⟩
      intro hi
      subst i
      rw [hbEq] at hb
      exact parabolic_not_axial hb (actual_positive_opening_target_orbit_axial R hL a m hm)
    · rintro ⟨i,a,m,hi,hm,hbEq⟩
      exact actual_opening_parabolic_of_retained_orbit t R d hd b
        ⟨i,a,m,(hZ i).mp hi,hm,hbEq⟩

end WP.V5.Brownian.BC.OpeningHead
