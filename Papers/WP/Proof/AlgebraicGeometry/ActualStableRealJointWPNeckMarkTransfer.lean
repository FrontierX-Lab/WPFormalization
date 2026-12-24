import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNode

/-! Transfer a two-point disk through the actual geometric contraction. -/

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

namespace Projection

open Fibre Tail


open SepTree.Cutting Metric
local notation "o" => IsLocalRing.closedPoint ℂ
variable (A : Family g (n + 1)) (D : Drop A.family) (y : Point A.base)
local notation "C" => cartesianStableFamily A.family y
local notation "q" => D.old.prestable.projection
local notation "p" => A.family.prestable.projection

theorem transfer_ball [IsAffine A.base] [IsClosedImmersion y] (hr : 2 < 2 * g + n)
    (hs : Smooth (C).prestable.projection) (t : Fin n) (b : ℂ → Point D.old.prestable.curve)
    (a : ℂ) (r : ℝ) (hf : ∀ z, b z ≫ q = y) (hi : Set.InjOn b (ball 0 r))
    (h₀ : b 0 = y ≫ D.old.prestable.marks t)
    (ha : b a = y ≫ A.family.prestable.marks 0 ≫ D.c)
    (hp : ∀ z ∈ ball 0 r, Brody.Plot b z ∧ ∀ l, b z = y ≫ D.old.prestable.marks l → l = t) :
    ∃ f : ℂ → Point (C).prestable.curve,
      (∀ z, f z ≫ (C).prestable.projection = 𝟙 _) ∧ Set.InjOn f (ball 0 r) ∧
      f 0 = (C).prestable.marks t.succ ∧ f a = (C).prestable.marks 0 ∧ 0 < ‖a‖ ∧
      ∀ z ∈ ball 0 r, Brody.Plot f z ∧
        ∀ l, f z = (C).prestable.marks l → l = t.succ ∨ l = 0 := by
  let R := fibreMap y D.c D.over_base
  let _ : IsIso R := Tail.keep_iso A hr D y hs
  let j := R ≫ pullback.fst (q) y
  let f (z) := pullback.lift (b z) (𝟙 k) ((hf z).trans (Category.id_comp _).symm) ≫ inv R
  have he (z) : f z ≫ j = b z := by
    unfold f j
    rw [Category.assoc,IsIso.inv_hom_id_assoc]
    exact pullback.lift_fst _ _ _
  have hm (l) : (C).prestable.marks l ≫ j = y ≫ A.family.prestable.marks l ≫ D.c := by
    rw [show j = pullback.fst (p) y ≫ D.c from fibreMap_fst _ _ _,← Category.assoc]
    exact (congrArg (· ≫ D.c) (cartesianMarks_fst (p) y _
      A.family.prestable.section_eq l)).trans (Category.assoc _ _ _)
  have ht : f 0 = (C).prestable.marks t.succ := by
    apply (cancel_mono j).mp
    rw [he,hm,D.marks,h₀]
  have hu : f a = (C).prestable.marks 0 := (cancel_mono j).mp
    ((he a).trans (ha.trans (hm _).symm))
  refine ⟨f,?_,fun _ hu _ hv h => hi hu hv (by rw [← he,← he,h]),ht,hu,?_,?_⟩
  · intro z
    change f z ≫ pullback.snd (p) y = 𝟙 _
    rw [← show R ≫ pullback.snd (q) y = _ from fibreMap_snd _ _ _]
    unfold f
    rw [Category.assoc,IsIso.inv_hom_id_assoc]
    exact pullback.lift_snd _ _ _
  · apply norm_pos_iff.mpr
    rintro rfl
    exact Fin.succ_ne_zero t
      (Orders.marks_injective («C» := cartesianStableFamily A.family y)
        (ht.symm.trans hu))
  intro z hz
  refine ⟨((hp z hz).1.fibre (q) y hf).post (inv R),?_⟩
  intro l hl
  rcases Fin.eq_zero_or_eq_succ l with hl'|⟨u,rfl⟩
  · exact Or.inr hl'
  left
  apply congrArg Fin.succ
  apply (hp z hz).2
  rw [← he,hl,hm,D.marks]

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
