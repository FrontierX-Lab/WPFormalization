import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDualDescent
import Mathlib.Dynamics.PeriodicPts.Defs

/-! Splitting the true quadrangular faces along their recovered red
diagonals gives a permutation of the original black darts. Its
orbits are indexed by the unique decreasing dart of each split face. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)

local notation "D" => Dart n
local notation "DD" => RepointedDescendingDart c r
local notation "F" => c.facePermutation p
local notation "Down" => c.repointedDescends r
local notation "Delta" => c.repointedDiagonalFlip p r

private def replaceDescending (d : D) : D := by
  classical
  exact if hd : Down d then (Delta ⟨d,hd⟩).val else d

private theorem replaceDescending_of_down (d : DD) :
    replaceDescending c p r d.val = (Delta d).val := by
  classical
  exact dite_eq_left d.property

private theorem replaceDescending_of_up (d : D) (hd : ¬ Down d) :
    replaceDescending c p r d = d := by
  classical
  exact dite_eq_right hd

private theorem replaceDescending_involutive : Function.Involutive (replaceDescending c p r) := by
  classical
  intro d
  by_cases hd : Down d
  · let x : DD := ⟨d,hd⟩
    change replaceDescending c p r (replaceDescending c p r x.val) = x.val
    rw [replaceDescending_of_down c p r x,replaceDescending_of_down c p r (Delta x)]
    exact congrArg Subtype.val ((Delta).left_inv x)
  · rw [replaceDescending_of_up c p r d hd,replaceDescending_of_up c p r d hd]

/-- Contract the added red diagonals: switch the next decreasing
dart to its diagonal partner and retain every increasing incidence. -/
def diagonalContractionRotation : Equiv.Perm D :=
  (c.vertexRotation p).trans ⟨replaceDescending c p r,replaceDescending c p r,
    replaceDescending_involutive c p r,replaceDescending_involutive c p r⟩

theorem diagonalContractionRotation_of_up (d : D) (hd : ¬ Down (c.vertexRotation p d)) :
    c.diagonalContractionRotation p r d = c.vertexRotation p d :=
  replaceDescending_of_up c p r _ hd

theorem diagonalContractionRotation_of_down (d : D) (hd : Down (c.vertexRotation p d)) :
    c.diagonalContractionRotation p r d = (Delta ⟨c.vertexRotation p d,hd⟩).val := by
  change replaceDescending c p r (c.vertexRotation p d) = _
  exact replaceDescending_of_down c p r ⟨c.vertexRotation p d,hd⟩

/-- Diagonal contraction keeps the actual distinguished vertex's
darts separate from the contracted real vertices. -/
theorem diagonalContractionRotation_point_iff (d : D) :
    c.dartVertex (c.diagonalContractionRotation p r d) = r ↔ c.dartVertex d = r := by
  classical
  have hRank (a : DD) : c.dartVertex a.val ≠ r := by
    intro h
    have he := a.property
    rw [repointedDescends,h,SimpleGraph.dist_self] at he
    omega
  have hv := c.vertexRotation_preserves_vertex p d
  by_cases hd : Down (c.vertexRotation p d)
  · rw [c.diagonalContractionRotation_of_down p r d hd,←hv]
    exact iff_of_false (hRank _) (hRank ⟨_,hd⟩)
  · rw [c.diagonalContractionRotation_of_up p r d hd,hv]

/-- The exact split-face permutation on the original black darts. -/
def splitFacePermutation : Equiv.Perm D :=
  (dartFlip : Equiv.Perm D).trans (c.diagonalContractionRotation p r)

local notation "S" => c.splitFacePermutation p r

private theorem splitFace_step (d : D) : S d = replaceDescending c p r (F d) := rfl

private theorem four_face_steps (d : D) : F (F (F (F d))) = d := by
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using
    (c.facePermutation_exact_four p d).1

private theorem partner_of_iterate (d : DD) (k : ℕ) (hk₀ : 0 < k) (hk : k < 4)
    (h : Down (((F : D → D)^[k]) d.val)) :
    Delta d = (⟨((F : D → D)^[k]) d.val,h⟩ : DD) := by
  obtain ⟨a,_,hUnique⟩ := c.repointed_face_partner_unique p r d
  refine (hUnique _ (c.repointedDiagonalFlip_spec p r d)).trans (hUnique _ ⟨?_,?_⟩).symm
  · intro he
    exact (c.facePermutation_exact_four p d.val).2 k hk₀ hk (congrArg Subtype.val he)
  · apply (Quotient.sound ?_).symm
    exact ⟨(k : ℤ),by simp only [zpow_natCast,Equiv.Perm.coe_pow]⟩

private theorem closing_splitFace_step (d e : DD) (a : D)
    (ha : F a = e.val) (he : Delta d = e) : S a = d.val := by
  rw [splitFace_step,ha,replaceDescending_of_down]
  have hr : Delta (Delta d) = d := (Delta).left_inv d
  rw [he] at hr
  exact congrArg Subtype.val hr

private theorem down_in_splitFace_unique (d e : DD) (h : (S).SameCycle d.val e.val) : d = e := by
  classical
  apply Subtype.ext
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  have h4 := c.repointed_face_descent_count p r d.val
  change (if Down d.val then (1 : ℤ) else 0) + (if Down (F d.val) then 1 else 0) +
    (if Down (F (F d.val)) then 1 else 0) + (if Down (F (F (F d.val))) then 1 else 0) = 2 at h4
  by_cases h₁ : Down (F d.val)
  · have he := partner_of_iterate c p r d 1 (by decide) (by decide) h₁
    have hr : S d.val = d.val := closing_splitFace_step c p r d ⟨F d.val,h₁⟩ _ rfl he
    exact h.eq_of_left hr
  · have hFirst : S d.val = F d.val := by rw [splitFace_step,replaceDescending_of_up c p r _ h₁]
    by_cases h₂ : Down (F (F d.val))
    · have he := partner_of_iterate c p r d 2 (by decide) (by decide) h₂
      have hr : S (F d.val) = d.val := closing_splitFace_step c p r d ⟨F (F d.val),h₂⟩ _ rfl he
      have hPeriod : Function.IsPeriodicPt (S : D → D) 2 d.val := by
        change S (S d.val) = d.val
        rw [hFirst,hr]
      have hAt : ((S : D → D)^[k % 2]) d.val = e.val := by
        rw [hPeriod.iterate_mod_apply]
        simpa only [Equiv.Perm.coe_pow] using hk
      have hMod := Nat.mod_lt k (by decide : 0 < 2)
      have hCases : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hCases with hi | hi
      · rw [hi,Function.iterate_zero_apply] at hAt
        exact hAt
      · rw [hi] at hAt
        change S d.val = e.val at hAt
        rw [hFirst] at hAt
        exact (h₁ (hAt.symm ▸ e.property)).elim
    · have h₃ : Down (F (F (F d.val))) := by
        rw [ite_eq_left d.property,ite_eq_right h₁,ite_eq_right h₂] at h4
        split at h4 <;> omega
      have he := partner_of_iterate c p r d 3 (by decide) (by decide) h₃
      have hSecond : S (F d.val) = F (F d.val) := by
        rw [splitFace_step,replaceDescending_of_up c p r _ h₂]
      have hr : S (F (F d.val)) = d.val :=
        closing_splitFace_step c p r d ⟨F (F (F d.val)),h₃⟩ _ rfl he
      have hPeriod : Function.IsPeriodicPt (S : D → D) 3 d.val := by
        change S (S (S d.val)) = d.val
        rw [hFirst,hSecond,hr]
      have hAt : ((S : D → D)^[k % 3]) d.val = e.val := by
        rw [hPeriod.iterate_mod_apply]
        simpa only [Equiv.Perm.coe_pow] using hk
      have hMod := Nat.mod_lt k (by decide : 0 < 3)
      have hCases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hCases with hi | hi | hi
      · rw [hi,Function.iterate_zero_apply] at hAt
        exact hAt
      · rw [hi] at hAt
        change S d.val = e.val at hAt
        rw [hFirst] at hAt
        exact (h₁ (hAt.symm ▸ e.property)).elim
      · rw [hi] at hAt
        change S (S d.val) = e.val at hAt
        rw [hFirst,hSecond] at hAt
        exact (h₂ (hAt.symm ▸ e.property)).elim

private theorem preceding_descends (a : D) (ha : ¬ Down a)
    (h₃ : ¬ Down (F (F (F a)))) : Down (F (F a)) := by
  classical
  by_contra h₂
  have h := c.repointed_face_descent_count p r a
  change (if Down a then (1 : ℤ) else 0) + (if Down (F a) then 1 else 0) +
    (if Down (F (F a)) then 1 else 0) + (if Down (F (F (F a))) then 1 else 0) = 2 at h
  rw [ite_eq_right ha,ite_eq_right h₂,ite_eq_right h₃] at h
  split at h <;> omega

/-- The actual split face is named by its unique decreasing boundary dart. -/
def splitFaceOwner (d : D) : DD := by
  classical
  exact if hd : Down d then ⟨d,hd⟩ else
    if h₃ : Down (F (F (F d))) then ⟨F (F (F d)),h₃⟩ else
      ⟨F (F d),preceding_descends c p r d hd h₃⟩

theorem splitFaceOwner_of_descending (d : DD) :
    c.splitFaceOwner p r d.val = d := by
  classical
  exact dite_eq_left d.property

private theorem splitFaceOwner_sameCycle (d : D) :
    (S).SameCycle (c.splitFaceOwner p r d).val d := by
  classical
  by_cases hd : Down d
  · rw [splitFaceOwner,dite_eq_left hd]
  · by_cases h₃ : Down (F (F (F d)))
    · rw [splitFaceOwner,dite_eq_right hd,dite_eq_left h₃]
      refine ⟨1,?_⟩
      rw [zpow_one,splitFace_step,four_face_steps c p,replaceDescending_of_up c p r _ hd]
    · rw [splitFaceOwner,dite_eq_right hd,dite_eq_right h₃]
      refine ⟨2,?_⟩
      change S (S (F (F d))) = d
      have hEdge : S (F (F d)) = F (F (F d)) := by
        rw [splitFace_step,replaceDescending_of_up c p r _ h₃]
      rw [hEdge,splitFace_step,four_face_steps c p,replaceDescending_of_up c p r _ hd]

/-- The true split-face orbits coincide with the descending-dart
indexing used by the actual dual next-step permutation. -/
theorem splitFace_sameCycle_iff_owner (d e : D) :
    (S).SameCycle d e ↔ c.splitFaceOwner p r d = c.splitFaceOwner p r e := by
  have hD := splitFaceOwner_sameCycle c p r d
  have hE := splitFaceOwner_sameCycle c p r e
  refine ⟨fun h => down_in_splitFace_unique c p r _ _ (hD.trans (h.trans hE.symm)),fun h => ?_⟩
  rw [h] at hD
  exact hD.symm.trans hE

/-- Identify every actual split-face orbit with its original decreasing
boundary dart, retaining the exact face indexing used in the dual walk. -/
def splitFaceIndexEquiv : Quotient (SameCycle.setoid (S)) ≃ DD where
  toFun := Quotient.lift (c.splitFaceOwner p r) (fun d e h =>
    (c.splitFace_sameCycle_iff_owner p r d e).mp h)
  invFun d := ⟦d.val⟧
  left_inv q := Quotient.inductionOn q fun d =>
    Quotient.sound (splitFaceOwner_sameCycle c p r d)
  right_inv := c.splitFaceOwner_of_descending p r

/-- Crossing an actual black edge from its terminal split region
enters the region indexed by the previously recovered dual step. -/
theorem splitFaceOwner_flip_descending (d : DD) :
    c.splitFaceOwner p r (dartFlip d.val) = c.dualNext p r d := by
  classical
  have hd := d.property
  have hNot : ¬ Down (dartFlip d.val) := by
    intro h
    unfold repointedDescends at h hd
    rw [show dartFlip (dartFlip d.val) = d.val from (dartFlip : Equiv.Perm D).left_inv d.val] at h
    omega
  apply Subtype.ext
  rw [splitFaceOwner,dite_eq_right hNot]
  let a := dartFlip d.val
  change (if h₃ : Down (F (F (F a))) then (⟨F (F (F a)),h₃⟩ : DD) else
    ⟨F (F a),preceding_descends c p r a hNot h₃⟩).val =
    (if Down (F (F (F a))) then F (F (F a)) else F (F a))
  by_cases h₃ : Down (F (F (F a)))
  · simp only [dite_eq_left h₃,ite_eq_left h₃]
  · simp only [dite_eq_right h₃,ite_eq_right h₃]

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
