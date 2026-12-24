import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchMarkedLineUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchAttachmentPointUnique

/-! A fixed three-pointed tail has a unique inclusion into the geometric source curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open Clutch.Contract

variable {K : Type} [Field K]
    {F F' : StableMarkedCurveFamily (pt K) g n} {D : StableMarkedCurveFamily (pt K) 0 3}
    {G : StableMarkedCurveFamily (pt K) g (n + 1)} {t : Fin n}

theorem Split.meet_line (H : Split F t D G) (l : projectiveLine K ≅ D.prestable.curve) :
    IsPullback (F.prestable.marks t) (D.prestable.marks 2 ≫ l.inv) H.i (l.hom ≫ H.j) := by
  apply H.meet.of_iso (Iso.refl _) (Iso.refl _) l.symm (Iso.refl _)
  · simp
  · simp
  · simp
  simp

set_option maxHeartbeats 1800000 in
-- Conjugate the comparison to the common trinion and apply three-point rigidity.
theorem Split.rigid [IsAlgClosed K] [CharZero K] (A : StableMarkedCurveFamily S g (n + 1))
    (x : pt K ⟶ S) (y : pt K ⟶ k)
    (H : Split F t D (cartesianStableFamily A x)) (H' : Split F' t D (cartesianStableFamily A x))
    (l : projectiveLine K ≅ D.prestable.curve)
    (hl : l.hom ≫ D.prestable.projection = lineStructureMorphism K) : H.j = H'.j := by
  let u (b : Fin 3) := D.prestable.marks b ≫ l.inv
  let G := cartesianStableFamily A x
  let a := l.hom ≫ H.j
  let b := l.hom ≫ H'.j
  have h₀ : u 0 ≫ a = G.prestable.marks 0 := by
    unfold u a
    rw [Category.assoc,Iso.inv_hom_id_assoc,H.fresh]
  have h₁ : u 1 ≫ a = G.prestable.marks t.succ := by
    unfold u a
    rw [Category.assoc,Iso.inv_hom_id_assoc,H.here]
  have h₀' : u 0 ≫ b = G.prestable.marks 0 := by
    unfold u b
    rw [Category.assoc,Iso.inv_hom_id_assoc,H'.fresh]
  have h₁' : u 1 ≫ b = G.prestable.marks t.succ := by
    unfold u b
    rw [Category.assoc,Iso.inv_hom_id_assoc,H'.here]
  have ha : a ≫ G.prestable.projection = lineStructureMorphism K := by
    unfold a
    rw [Category.assoc,H.hj,hl]
  have hb : b ≫ G.prestable.projection = lineStructureMorphism K := by
    unfold b
    rw [Category.assoc,H'.hj,hl]
  have hu : u 2 ≫ lineStructureMorphism K = 𝟙 _ := by
    unfold u
    rw [← hl,Category.assoc,Iso.inv_hom_id_assoc,D.prestable.section_eq]
  have hc : Set.range H'.i ∪ Set.range b = Set.univ := by
    change Set.range H'.i ∪ Set.range (H'.j ∘ l.hom) = _
    rw [Set.range_comp,l.hom.surjective.range_eq,Set.image_univ,H'.cover]
  obtain ⟨e,he,_⟩ := marked_line_iso_unique_fibre A x t a b _ _ _ _ h₀ h₁ h₀' h₁'
  have hm : ∀ s : Fin 3, u s ≫ e.hom = u s := by
    intro s
    fin_cases s
    · apply (cancel_mono b).mp
      exact (Category.assoc _ _ _).trans ((congrArg (u 0 ≫ ·) he).trans (h₀.trans h₀'.symm))
    · apply (cancel_mono b).mp
      exact (Category.assoc _ _ _).trans ((congrArg (u 1 ≫ ·) he).trans (h₁.trans h₁'.symm))
    exact attachment_point_unique G.prestable.projection (H.meet_line l) (H'.meet_line l)
      (stable_mark_dense F t) hc ha hb hu hu e he
  let m := l.symm ≪≫ e ≪≫ l
  have hj : m.hom ≫ H'.j = H.j := by
    change (l.inv ≫ e.hom ≫ l.hom) ≫ H'.j = H.j
    rw [Category.assoc,Category.assoc,show e.hom ≫ l.hom ≫ H'.j = l.hom ≫ H.j from he,
      Iso.inv_hom_id_assoc]
  have hg : m.hom ≫ D.prestable.projection = D.prestable.projection := by
    rw [← H'.hj,← Category.assoc,hj,H.hj,H'.hj]
  have ht : ∀ s, D.prestable.marks s ≫ m.hom = D.prestable.marks s := by
    intro s
    change _ ≫ l.inv ≫ e.hom ≫ l.hom = _
    rw [← Category.assoc,← Category.assoc,show _ ≫ e.hom = _ from hm s,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  let r : D ⟶ D := ⟨m,hg,ht⟩
  let z := actualStableTrinionLocallyNoetherian_isTerminal y
  have hr : r = 𝟙 _ := (cancel_mono (z.from D)).mp (z.hom_ext _ _)
  have hi : m.hom = 𝟙 _ := congrArg (fun w : D ⟶ D => w.iso.hom) hr
  rwa [hi,Category.id_comp,eq_comm] at hj

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
