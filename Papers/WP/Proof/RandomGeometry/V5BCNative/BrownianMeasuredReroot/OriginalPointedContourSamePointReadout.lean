import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedContourCycle
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourFirstReturnTransport

/-! A rooted isomorphism preserving the distinguished point preserves
every numbered descending dart and the original opposite pairing. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe u v
variable {V : Type u} {U : Type v} {n l : ℕ}
  (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)
  (a : FiniteLabelledContour U l) (q : a.OppositeCornerPairing)

/-- A rooted contour dart bijection retaining the original descending predicate. -/
structure DescendingIso (b t : Bool) where
  dart : Dart n ≃ Dart l
  rotate : Function.Semiconj dart (c.vertexRotation p) (a.vertexRotation q)
  flip : ∀ d, dart (dartFlip d) = dartFlip (dart d)
  descend : ∀ d, c.repointedDescends none d ↔ a.repointedDescends none (dart d)
  root : dart (⟨0, c.size_pos⟩, b) = (⟨0, a.size_pos⟩, t)

namespace DescendingIso

variable {c p a q} {b t : Bool} (g : DescendingIso c p a q b t)

local notation "X" => RepointedDescendingDart c none
local notation "Y" => RepointedDescendingDart a none
local notation "F" => c.repointedDiagonalFlip p none
local notation "G" => a.repointedDiagonalFlip q none
local notation "R" => c.repointedVertexRotation p none
local notation "S" => a.repointedVertexRotation q none

/-- Restriction to the original descending darts. -/
def down : X ≃ Y :=
  transportReturnDart g.dart (c.repointedDescends none) (a.repointedDescends none) g.descend

include g in
theorem bit : b = t := by
  have h := g.descend (⟨0, c.size_pos⟩, b)
  rw [g.root, c.repointedDescends_original_iff, a.repointedDescends_original_iff] at h
  change b = false ↔ t = false at h
  cases b <;> cases t <;> simp_all

private theorem at_zero :
    g.down (c.originalDescendingDart ⟨0, c.size_pos⟩) =
      a.originalDescendingDart ⟨0, a.size_pos⟩ := by
  apply Subtype.ext
  change g.dart (⟨0, c.size_pos⟩, false) = (⟨0, a.size_pos⟩, false)
  have h := g.root
  have hbit := g.bit
  subst t
  cases b with
  | false => exact h
  | true => rw [show (⟨0, c.size_pos⟩, false) = dartFlip (⟨0, c.size_pos⟩, true) from rfl,
      g.flip, h]; rfl

private theorem face {d e : Dart n}
    (h : (⟦d⟧ : RepointedFace c p) = ⟦e⟧) :
    (⟦g.dart d⟧ : RepointedFace a q) = ⟦g.dart e⟧ := by
  have hS : (c.facePermutation p).SameCycle d e := Quotient.exact h
  obtain ⟨k, hk⟩ := hS.exists_nat_pow_eq
  have hC : Function.Semiconj g.dart (c.facePermutation p) (a.facePermutation q) := by
    intro x
    change g.dart (c.vertexRotation p (dartFlip x)) = a.vertexRotation q (dartFlip (g.dart x))
    rw [g.rotate (dartFlip x), g.flip]
  apply Quotient.sound
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow, ← hC.iterate_right k]
  rw [Equiv.Perm.coe_pow] at hk
  rw [hk]

theorem diagonal (d : X) : g.down (F d) = G (g.down d) := by
  have z := c.repointedDiagonalFlip_spec p none d
  apply (a.repointed_face_partner_unique q none (g.down d)).unique _
    (a.repointedDiagonalFlip_spec q none (g.down d))
  exact ⟨fun h => z.1 (g.down.injective h), g.face z.2⟩

theorem cycle (d : X) : g.down (c.repointedContourCycle p none d) =
    a.repointedContourCycle q none (g.down d) := by
  classical
  have rot (x : X) : g.down (R x) = S (g.down x) :=
    firstReturnPerm_comm_transport g.dart (c.vertexRotation p) (a.vertexRotation q)
      (c.repointedDescends none) (a.repointedDescends none) g.rotate g.descend x
  change g.down ((R).symm (F d)) = (S).symm (G (g.down d))
  apply (S).injective
  rw [← rot, Equiv.apply_symm_apply, Equiv.apply_symm_apply, g.diagonal]

theorem wrap (k : ℕ) :
    g.down (c.originalDescendingDart (c.wrap k)) = a.originalDescendingDart (a.wrap k) := by
  induction k with
  | zero =>
    rw [show c.wrap 0 = ⟨0, c.size_pos⟩ by exact Fin.ext (Nat.zero_mod _),
      show a.wrap 0 = ⟨0, a.size_pos⟩ by exact Fin.ext (Nat.zero_mod _)]
    exact g.at_zero
  | succ k ih =>
    rw [← c.finRotate_wrap, ← a.finRotate_wrap,
      ← c.repointedContourCycle_original p, ← a.repointedContourCycle_original q,
      g.cycle, ih]

theorem numbered (i : Fin n) (j : Fin l) (h : i.val = j.val) :
    g.down (c.originalDescendingDart i) = a.originalDescendingDart j := by
  have hK := g.wrap i.val
  rw [show c.wrap i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt), h,
    show a.wrap j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at hK
  exact hK

include g in
theorem opposite_number (hLen : n = l) (i : Fin n) (j : Fin l) (h : i.val = j.val) :
    (p.flip i).val = (q.flip j).val := by
  let k := finCongr hLen (p.flip i)
  have hz := g.diagonal (c.originalDescendingDart i)
  rw [c.repointedDiagonalFlip_original, g.numbered i j h, a.repointedDiagonalFlip_original,
    g.numbered (p.flip i) k rfl] at hz
  exact congrArg (fun d : Y => d.val.1.val) hz

end DescendingIso
end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
