import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Pair the two descending darts in each actual successor face at an
arbitrary distinguished point. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open scoped BigOperators

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)

local notation "D" => Dart n
local notation "F" => c.facePermutation p

/-- A face is the orbit of the original face permutation. -/
abbrev RepointedFace := Quotient (Equiv.Perm.SameCycle.setoid F)

/-- The dart type of the inverse diagonal construction at the new point. -/
abbrev RepointedDescendingDart (r : Option V) :=
  {d : D // c.repointedDescends r d}

private def faceAt (d : D) (i : Fin 4) : D := ((F : D → D)^[i.val]) d

private theorem faceAt_same (d : D) (i : Fin 4) :
    (⟦faceAt c p d i⟧ : RepointedFace c p) = ⟦d⟧ := by
  apply Eq.symm
  apply Quotient.sound
  exact ⟨(i.val : ℤ),by simp only [faceAt, zpow_natCast, Equiv.Perm.coe_pow]⟩

private theorem exists_faceAt (d e : D)
    (h : (⟦e⟧ : RepointedFace c p) = ⟦d⟧) :
    ∃ i : Fin 4, faceAt c p d i = e := by
  have hCycle : (F : Equiv.Perm D).SameCycle d e := Quotient.exact h.symm
  have hPow : (F : Equiv.Perm D) ^ 4 = 1 := by
    apply Equiv.ext
    intro x
    simpa only [Equiv.Perm.coe_pow,Equiv.Perm.one_apply] using
      (c.facePermutation_exact_four p x).1
  have hOrder : orderOf (F : Equiv.Perm D) ≤ 4 :=
    Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hPow)
  obtain ⟨k,hk,hr⟩ := hCycle.exists_pow_eq'
  exact ⟨⟨k,hk.trans_le hOrder⟩,by simpa only [faceAt,Equiv.Perm.coe_pow] using hr⟩

private theorem faceAt_nonzero_ne (d : D) (i : Fin 4) (hi : i ≠ 0) :
    faceAt c p d i ≠ d :=
  (c.facePermutation_exact_four p d).2 i.val
    (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))) i.isLt

private theorem repointed_descent_positions_card (r : Option V) (d : D) : by
    classical
    exact (Finset.univ.filter (fun i : Fin 4 =>
      c.repointedDescends r (faceAt c p d i))).card = 2 := by
  classical
  let down (i : Fin 4) := c.repointedDescends r (faceAt c p d i)
  have h : (∑ i : Fin 4, (if down i then (1 : ℤ) else 0)) = 2 := by
    have hCount := c.repointed_face_descent_count p r d
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (if c.repointedDescends r d then (1 : ℤ) else 0) +
      ((if c.repointedDescends r (F d) then 1 else 0) +
        ((if c.repointedDescends r (F (F d)) then 1 else 0) +
          (if c.repointedDescends r (F (F (F d))) then 1 else 0))) = 2
    simpa only [add_assoc] using hCount
  change (Finset.univ.filter down).card = 2
  rw [Finset.card_filter]
  exact_mod_cast h

private theorem other_descent_position (r : Option V) (d : RepointedDescendingDart c r) :
    ∃ i : Fin 4, i ≠ 0 ∧ c.repointedDescends r
      (faceAt c p d.val i) ∧ ∀ j : Fin 4, j ≠ 0 →
      c.repointedDescends r (faceAt c p d.val j) → j = i := by
  classical
  let S : Finset (Fin 4) := Finset.univ.filter fun i =>
    c.repointedDescends r (faceAt c p d.val i)
  have hCard : S.card = 2 := repointed_descent_positions_card c p r d.val
  have hZero : (0 : Fin 4) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.property⟩
  obtain ⟨a,b,hab,hS⟩ := Finset.card_eq_two.mp hCard
  rw [hS,Finset.mem_insert,Finset.mem_singleton] at hZero
  rcases hZero with ha | hb
  · refine ⟨b,fun hb => hab (ha.symm.trans hb.symm),?_,?_⟩
    · exact (Finset.mem_filter.mp (show b ∈ S by simp [hS])).2
    · intro j hj hDown
      have hJ : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hDown⟩
      rw [hS,Finset.mem_insert,Finset.mem_singleton] at hJ
      exact hJ.elim (fun h => False.elim (hj (h.trans ha.symm))) id
  · refine ⟨a,fun ha => hab (ha.trans hb),?_,?_⟩
    · exact (Finset.mem_filter.mp (show a ∈ S by simp [hS])).2
    · intro j hj hDown
      have hJ : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hDown⟩
      rw [hS,Finset.mem_insert,Finset.mem_singleton] at hJ
      exact hJ.elim id (fun h => False.elim (hj (h.trans hb.symm)))

/-- Every descending dart has a unique other descending dart in the
same original quadrangular face after re-pointing. -/
theorem repointed_face_partner_unique (r : Option V)
    (d : RepointedDescendingDart c r) :
    ∃! e : RepointedDescendingDart c r, e ≠ d ∧
      (⟦e.val⟧ : RepointedFace c p) = ⟦d.val⟧ := by
  obtain ⟨i,hi,hDown,hUnique⟩ := other_descent_position c p r d
  let e : RepointedDescendingDart c r := ⟨_,hDown⟩
  refine ⟨e,⟨fun h => faceAt_nonzero_ne c p d.val i hi (congrArg Subtype.val h),
    faceAt_same c p d.val i⟩,?_⟩
  intro b hb
  obtain ⟨j,hj⟩ := exists_faceAt c p d.val b.val hb.2
  have hj₀ : j ≠ 0 := by
    intro h
    subst j
    exact hb.1 (Subtype.ext hj.symm)
  have hji := hUnique j hj₀ (hj.symm ▸ b.property)
  exact Subtype.ext (hj.symm.trans (congrArg (faceAt c p d.val) hji))

private def repointedFacePartner (r : Option V) (d : RepointedDescendingDart c r) :
    RepointedDescendingDart c r :=
  Classical.choose (repointed_face_partner_unique c p r d)

private theorem repointedFacePartner_spec (r : Option V) (d : RepointedDescendingDart c r) :
    repointedFacePartner c p r d ≠ d ∧
      (⟦(repointedFacePartner c p r d).val⟧ : RepointedFace c p) =
        ⟦d.val⟧ :=
  (Classical.choose_spec (repointed_face_partner_unique c p r d)).1

/-- Passing across the recovered diagonal is a fixed-point-free
involution on the actual re-pointed descending darts. -/
def repointedDiagonalFlip (r : Option V) :
    Equiv.Perm (RepointedDescendingDart c r) := by
  let f := repointedFacePartner c p r
  have hf : Function.Involutive f := by
    intro d
    have h := repointedFacePartner_spec c p r d
    exact ((Classical.choose_spec
      (repointed_face_partner_unique c p r (f d))).2 d
      ⟨Ne.symm h.1,h.2.symm⟩).symm
  exact ⟨f,f,hf,hf⟩

/-- The recovered re-pointed diagonal stays in its actual face and
exchanges two different darts. -/
theorem repointedDiagonalFlip_spec (r : Option V)
    (d : RepointedDescendingDart c r) :
    repointedDiagonalFlip c p r d ≠ d ∧
      (⟦(repointedDiagonalFlip c p r d).val⟧ :
        RepointedFace c p) = ⟦d.val⟧ :=
  repointedFacePartner_spec c p r d

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
