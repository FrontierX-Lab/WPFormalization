import Papers.WP.Proof.Geometry.HyperbolicLocalShortSpectrum
import Papers.WP.Proof.Geometry.PoincareBallArea

/-! Exponential counting from literal orbit packing in the physical
hyperbolic plane and the original primitive representatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FreeLoops

open WP.Geometry.HyperbolicArea

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (z : ℍ)

open Real in
/-- Packing balls around representatives of the distinct deck translates
bounds their number with the exact exponential rate of the original area. -/
theorem bounded_deck_displacement_card (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hSep : ∀ a : Γ, a ≠ 1 → 2 * ρ ≤ dist z ((a : SL(2, ℝ)) • z)) :
    (Nat.card {a : Γ // dist z ((a : SL(2, ℝ)) • z) ≤ R} : ℝ) ≤
      (exp ρ / (cosh ρ - 1)) * exp R := by
  classical
  let D := {a : Γ | dist z ((a : SL(2, ℝ)) • z) ≤ R}
  have hFinite := finite_bounded_deck_displacement Γ z R
  let : Fintype D := hFinite.fintype
  let center (a : D) := ((a.val : SL(2, ℝ)) • z)
  let V (a : D) := ball (center a) ρ
  have hDisjoint : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro a b hab
    have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    have hsep : 2 * ρ ≤ dist (center a) (center b) := by
      have h := hSep (a.val⁻¹ * b.val) (by
        intro h
        apply hne
        exact inv_mul_eq_one.mp h)
      have he : dist z (((a.val⁻¹ * b.val : Γ) : SL(2, ℝ)) • z) =
          dist (center a) (center b) := by
        rw [← (isometry_smul ℍ (a.val : SL(2, ℝ))).dist_eq z _]
        simp only [center, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul]
      exact h.trans_eq he
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ht := dist_triangle (center a) x (center b)
    have hx' : dist (center a) x < ρ := by rw [dist_comm]; exact hx
    have hy' : dist x (center b) < ρ := hy
    linarith only [hsep, ht, hx', hy']
  have hSub : (⋃ a : D, V a) ⊆ ball z (R + ρ) := by
    intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    have ht := dist_triangle x (center a) z
    have ha' : dist x (center a) < ρ := ha
    have hc : dist (center a) z ≤ R := (dist_comm _ _).trans_le a.property
    exact (ht.trans_lt (add_lt_add_of_lt_of_le ha' hc)).trans_eq (add_comm ρ R)
  have hSum := measure_iUnion hDisjoint (fun _ => isOpen_ball.measurableSet :
    ∀ a : D, MeasurableSet (V a)) (μ := (volume : Measure ℍ))
  have hPack : (Fintype.card D : ℝ≥0∞) * ENNReal.ofReal (2 * π * (cosh ρ - 1)) ≤
      ENNReal.ofReal (2 * π * (cosh (R + ρ) - 1)) := by
    have h := measure_mono (μ := (volume : Measure ℍ)) hSub
    rw [hSum, volume_ball z (R + ρ) (add_nonneg hR hρ.le)] at h
    simpa only [V, volume_ball _ _ hρ.le, tsum_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] using h
  have hPos : 0 < cosh ρ - 1 := sub_pos.mpr (one_lt_cosh.mpr hρ.ne')
  have hVol : 0 < 2 * π * (cosh ρ - 1) := mul_pos (mul_pos (by norm_num) pi_pos) hPos
  have hArea : 0 ≤ 2 * π * (cosh (R + ρ) - 1) :=
    mul_nonneg (mul_pos (by norm_num) pi_pos).le (sub_nonneg.mpr (one_le_cosh _))
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPack
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hVol.le,
    ENNReal.toReal_ofReal hArea] at hReal
  have hCosh : cosh (R + ρ) - 1 ≤ exp (R + ρ) := by
    have h := exp_le_exp.mpr (neg_le_self (add_nonneg hR hρ.le))
    rw [Real.cosh_eq]
    linarith only [h]
  have hBound : (Fintype.card D : ℝ) * (2 * π * (cosh ρ - 1)) ≤
      2 * π * (exp (R + ρ)) :=
    hReal.trans (mul_le_mul_of_nonneg_left hCosh (mul_pos (by norm_num) pi_pos).le)
  change (Nat.card D : ℝ) ≤ _
  rw [Nat.card_eq_fintype_card]
  have hDiv := (le_div_iff₀ hVol).mpr hBound
  have hFactor : 2 * π * exp (R + ρ) / (2 * π * (cosh ρ - 1)) =
      (exp ρ / (cosh ρ - 1)) * exp R := by
    rw [exp_add]
    field_simp [hPos.ne', pi_pos.ne']
  rwa [hFactor] at hDiv

open Axial Axial.Classification PrimitiveAxisBridge Real

/-- The bounded primitive classes hitting a literal original ball are
counted by distinct bounded deck representatives at its genuine lift. -/
theorem primitive_count_meeting_ball [IsCancelSMul Γ ℍ] (ρ L R : ℝ)
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hSep : ∀ a : Γ, a ≠ 1 → 2 * ρ ≤ dist z ((a : SL(2, ℝ)) • z)) :
    let S := {c : Classes.Primitive Γ | Classes.length Γ c ≤ L ∧
      (Classes.trace Γ c ∩ closedBall (OrbitSurface.projection Γ z) R).Nonempty}
    S.Finite ∧ (Nat.card S : ℝ) ≤ (exp (2 * R + ρ) / (cosh ρ - 1)) * exp L := by
  classical
  intro S
  let D := {γ : Γ | dist z ((γ : SL(2, ℝ)) • z) ≤ L + 2 * R}
  have hD : D.Finite := finite_bounded_deck_displacement Γ z (L + 2 * R)
  let : Finite D := hD.to_subtype
  have hrep (c : S) : ∃ γ : Γ, γ ∈ D ∧
      ∃ hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|,
      ∃ hpγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ,
        Classes.classOf Γ (primitiveAxis Γ γ hγ hpγ) = c.val :=
    exists_bounded_deck_of_class_meets_ball Γ z L R c.val c.property.1 c.property.2
  choose γ hmem hhyper hprimitive hclass using hrep
  let F : S → D := fun c => ⟨γ c, hmem c⟩
  have hF : Function.Injective F := by
    intro c d he
    have heγ : γ c = γ d := congrArg Subtype.val he
    apply Subtype.ext
    calc
      c.val = Classes.classOf Γ (primitiveAxis Γ (γ c) (hhyper c) (hprimitive c)) := (hclass c).symm
      _ = Classes.classOf Γ (primitiveAxis Γ (γ d) (hhyper d) (hprimitive d)) := by congr 2
      _ = d.val := hclass d
  let : Finite S := Finite.of_injective F hF
  refine ⟨Set.finite_coe_iff.mp inferInstance, ?_⟩
  have hCard : (Nat.card S : ℝ) ≤ (Nat.card D : ℝ) := by
    exact_mod_cast Nat.card_le_card_of_injective F hF
  have hb := bounded_deck_displacement_card Γ z ρ (L + 2 * R) hρ (by positivity) hSep
  apply hCard.trans (hb.trans_eq _)
  rw [exp_add, exp_add]
  ring

end WP.Geometry.HyperbolicModel.FreeLoops
