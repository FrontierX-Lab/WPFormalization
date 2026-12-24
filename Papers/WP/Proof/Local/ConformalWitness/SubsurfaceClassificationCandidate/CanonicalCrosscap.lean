import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.CrosscapChord
import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.TwistedStrip

/-! The first paired crosscap in the literal stock nonorientable quotient
contains an open Möbius strip. The proof computes the actual quotient
fibers of the chord rectangle, including its reflected seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Set Function
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate

private theorem boundaryPoint_inj_Icc_Ioo {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (he : ClosedUnitDisc.bdyPtOfReal a = ClosedUnitDisc.bdyPtOfReal b) : a = b := by
  have hv := congrArg (fun z : ClosedUnitDisc => z.val) he
  change (Circle.exp (2 * Real.pi * a) : ℂ) = (Circle.exp (2 * Real.pi * b) : ℂ) at hv
  have hc : Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) := Subtype.ext hv
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hc
  have hk' : a = b + (k : ℝ) := by
    apply mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
    linarith only [hk]
  have hlo : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [ha.1, hb.2])
  have hhi : k < (1 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < 1 by linarith [ha.2, hb.1])
  have hzero : k = 0 := by omega
  simpa [hzero] using hk'

private theorem boundaryPoint_num_inj {N a b : ℝ} (hN : 0 < N)
    (ha : a ∈ Icc 0 N) (hb : b ∈ Ioo 0 N)
    (he : ClosedUnitDisc.bdyPtOfReal (a / N) = ClosedUnitDisc.bdyPtOfReal (b / N)) : a = b := by
  apply (div_left_inj' hN.ne').mp
  apply boundaryPoint_inj_Icc_Ioo _ _ he
  · exact ⟨div_nonneg ha.1 hN.le, (div_le_one hN).mpr ha.2⟩
  · exact ⟨div_pos hb.1 hN, (div_lt_one hN).mpr hb.2⟩

private theorem norm_boundaryPoint (a : ℝ) : ‖(ClosedUnitDisc.bdyPtOfReal a).val‖ = 1 :=
  a.fourierChar.norm_coe

private theorem interior_point_eqvGen_singleton {p b : ℕ} {x y : ClosedUnitDisc}
    (hx : ‖x.val‖ < 1) (he : Relation.EqvGen (NonOrientableRel p b) x y) : x = y := by
  have h : ∀ {u v}, NonOrientableRel p b u v → (u = x ↔ v = x) := by
    intro u v huv
    cases huv <;> constructor <;> intro h <;>
      exfalso <;> have hnorm := congrArg (fun z : ClosedUnitDisc => ‖z.val‖) h <;>
      rw [norm_boundaryPoint] at hnorm <;> linarith
  have he' {u v : ClosedUnitDisc} (huv : Relation.EqvGen (NonOrientableRel p b) u v) :
      u = x ↔ v = x := by
    induction huv with
    | rel _ _ hr => exact h hr
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ((he' he).mp rfl).symm

private def sideCount (p b : ℕ) : ℝ := 2 * p + 3 * b

private def firstPair (N r : ℝ) (z : ClosedUnitDisc) : Prop :=
  z = ClosedUnitDisc.bdyPtOfReal (r / N) ∨
    z = ClosedUnitDisc.bdyPtOfReal ((1 + r) / N)

private theorem firstPair_gen {p b : ℕ} (hp : 1 ≤ p) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) {x y : ClosedUnitDisc} (h : NonOrientableRel p b x y) :
    firstPair (sideCount p b) r x ↔ firstPair (sideCount p b) r y := by
  let N := sideCount p b
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hbR : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  have hN : 2 ≤ N := by unfold N sideCount; linarith
  have hN₀ : 0 < N := by linarith
  have hr : r ∈ Ioo 0 N := ⟨hr₀, by linarith⟩
  have hr' : 1 + r ∈ Ioo 0 N := ⟨by linarith, by linarith⟩
  have hAbove (v : ℝ) (hv₀ : 2 ≤ v) (hv₁ : v ≤ N) :
      ¬ firstPair N r (ClosedUnitDisc.bdyPtOfReal (v / N)) := by
    rintro (he | he)
    · have := boundaryPoint_num_inj hN₀ ⟨by linarith, hv₁⟩ hr he
      linarith
    · have := boundaryPoint_num_inj hN₀ ⟨by linarith, hv₁⟩ hr' he
      linarith
  cases h with
  | a v i =>
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hip : (i.val : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr i.isLt)
    have ha (j : ℝ) (hj : j ∈ Icc 0 N) (hlo : 2 ≤ j) :
        ¬ firstPair N r (ClosedUnitDisc.bdyPtOfReal (j / N)) := hAbove j hlo hj.2
    have hV₀ : 0 ≤ v.val := v.property.1
    have hV₁ : v.val ≤ 1 := v.property.2
    have hLo : 2 * (i.val : ℝ) + v.val ∈ Icc 0 N := by
      unfold N sideCount
      constructor <;> linarith
    have hHi : 2 * (i.val : ℝ) + 1 + v.val ∈ Icc 0 N := by
      unfold N sideCount
      constructor <;> linarith
    change firstPair N r (ClosedUnitDisc.bdyPtOfReal ((2 * (i.val : ℝ) + v.val) / N)) ↔
      firstPair N r (ClosedUnitDisc.bdyPtOfReal ((2 * (i.val : ℝ) + 1 + v.val) / N))
    by_cases hi : i.val = 0
    · have hiR : (i.val : ℝ) = 0 := by exact_mod_cast hi
      simp only [hiR, mul_zero, zero_add] at hLo hHi ⊢
      constructor
      · rintro (he | he)
        · have hvr := boundaryPoint_num_inj hN₀ hLo hr he
          exact Or.inr (by rw [hvr])
        · have := boundaryPoint_num_inj hN₀ hLo hr' he
          linarith
      · rintro (he | he)
        · have := boundaryPoint_num_inj hN₀ hHi hr he
          linarith
        · have hvr := boundaryPoint_num_inj hN₀ hHi hr' he
          exact Or.inl (by rw [add_left_cancel hvr])
    · have hiR : 1 ≤ (i.val : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi)
      exact iff_of_false (ha _ hLo (by linarith)) (ha _ hHi (by linarith))
  | c v i =>
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hib : (i.val : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr i.isLt
    have hv0 : 0 ≤ v.val := v.property.1
    have hv1 : v.val ≤ 1 := v.property.2
    have hNeg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 3 * b) :
        ¬ firstPair N r (ClosedUnitDisc.bdyPtOfReal (-u / N)) := by
      have hshift : ClosedUnitDisc.bdyPtOfReal ((N - u) / N) =
          ClosedUnitDisc.bdyPtOfReal (-u / N) := by
        rw [sub_div, div_self hN₀.ne', sub_eq_add_neg, add_comm (1 : ℝ), ← neg_div]
        simpa only [Int.cast_one] using ClosedUnitDisc.bdyPtOfReal_add_int (-u / N) 1
      rw [← hshift]
      exact hAbove (N - u) (by unfold N sideCount; linarith) (by linarith)
    exact iff_of_false (hNeg (3 * i.val + v.val) (by positivity) (by linarith))
      (hNeg (3 * i.val + 3 - v.val) (by linarith) (by linarith))

private theorem firstPair_of_eqvGen {p b : ℕ} (hp : 1 ≤ p) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) {x y : ClosedUnitDisc}
    (h : Relation.EqvGen (NonOrientableRel p b) x y) :
    firstPair (sideCount p b) r x ↔ firstPair (sideCount p b) r y := by
  induction h with
  | rel _ _ h => exact firstPair_gen hp hr₀ hr₁ h
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The literal stock quotient of any positive crosscap genus contains
an open Möbius strip with its exact deck fibers. -/
theorem exists_canonical_crosscap_strip (p b : ℕ) (hp : 1 ≤ p) :
    ∃ f : C(ℝ × ℝ, Quot (NonOrientableRel p b)),
      (∀ x y, f (x + 1, -y) = f (x, y)) ∧
      (∀ s t, f s = f t → ∃ k : ℤ, s.1 = t.1 + k ∧ s.2 = (-1 : ℝ) ^ k * t.2) := by
  let N := sideCount p b
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hbR : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  have hN : 2 ≤ N := by unfold N sideCount; linarith
  have hN₀ : 0 < N := by linarith
  let g : C(unitInterval × ℝ, Quot (NonOrientableRel p b)) :=
    ⟨Quot.mk _ ∘ crosscapChord N, continuous_quot_mk.comp (crosscapChord N).continuous⟩
  refine exists_twisted_strip_of_fundamental_rectangle g ?_ ?_
  · intro y
    change Quot.mk (NonOrientableRel p b) (crosscapChord N (1, y)) =
      Quot.mk (NonOrientableRel p b) (crosscapChord N (0, -y))
    rw [crosscapChord_at_one, crosscapChord_at_zero]
    apply Eq.symm
    apply Quot.sound
    have h := crosscapParameter_bounds (-y)
    let r : unitInterval := ⟨crosscapParameter (-y), by constructor <;> linarith [h.1, h.2]⟩
    simpa only [r, N, sideCount, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add] using
      (NonOrientableRel.a (p := p) (n := b) r (⟨0, by omega⟩ : Fin p))
  · intro s t y z hs ht he
    have hQ : Relation.EqvGen (NonOrientableRel p b)
        (crosscapChord N (s, y)) (crosscapChord N (t, z)) := Quot.eqvGen_exact he
    have hs' : s.val < 1 := hs
    have ht' : t.val < 1 := ht
    by_cases hs₀ : s = 0
    · by_cases ht₀ : t = 0
      · subst s t
        rw [crosscapChord_at_zero, crosscapChord_at_zero] at hQ
        have hy := crosscapParameter_bounds y
        have hz := crosscapParameter_bounds z
        have hP := (firstPair_of_eqvGen hp (by linarith [hy.1]) (by linarith [hy.2]) hQ).mp
          (Or.inl rfl)
        rcases hP with hEq | hEq
        · refine ⟨rfl, crosscapParameter_injective ?_⟩
          apply Eq.symm
          exact boundaryPoint_num_inj hN₀ ⟨by linarith [hz.1], by linarith [hz.2]⟩
            ⟨by linarith [hy.1], by linarith [hy.2]⟩ hEq
        · have h := boundaryPoint_num_inj hN₀ ⟨by linarith [hz.1], by linarith [hz.2]⟩
            ⟨by linarith [hy.1], by linarith [hy.2]⟩ hEq
          linarith
      · have ht₀' : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => ht₀ (Subtype.ext h.symm))
        exact Prod.mk.inj ((crosscapChord_injective hN)
          (interior_point_eqvGen_singleton (crosscapChord_norm_lt hN t z ht₀' ht') hQ.symm).symm)
    · have hs₀' : 0 < s.val := lt_of_le_of_ne s.property.1 (fun h => hs₀ (Subtype.ext h.symm))
      exact Prod.mk.inj ((crosscapChord_injective hN)
        (interior_point_eqvGen_singleton (crosscapChord_norm_lt hN s y hs₀' hs') hQ))

end WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
