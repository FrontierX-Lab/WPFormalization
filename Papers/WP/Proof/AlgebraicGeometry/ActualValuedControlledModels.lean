import Papers.WP.Proof.AlgebraicGeometry.ActualValuedMarkedSplits

/-! A separated model retaining its ordered tail data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

variable [Algebra ℂ R]

variable [IsDomain R] [ValuationRing R] {I : Type} [Fintype I]
local notation "o" => IsLocalRing.closedPoint R

theorem separate_marked (n : ℕ) (p : S ⟶ B) [IsSeparated p]
    (t : I → (B ⟶ S)) (h : ∀ k, Nonempty (AxisChart p (t k)))
    (ht : Function.Injective t) (hc : (conflicts t).card ≤ n) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ S) (w : I → (B ⟶ Y)), MarkedChain p f t w ∧
      (∀ i, w i ≫ f = t i) ∧ (∀ i, Nonempty (AxisChart (f ≫ p) (w i))) ∧
      Function.Injective (fun i => w i o) := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h₀ : Function.Injective (fun i => t i o)
    · exact ⟨S, 𝟙 _, t, MarkedChain.refl _ _, fun _ => Category.comp_id _,
        by rw [Category.id_comp]; exact h, h₀⟩
    rw [Function.Injective] at h₀
    push Not at h₀
    obtain ⟨j, i, he, hij⟩ := h₀
    let F := (h i).some
    obtain ⟨d, D, w, hd, hm, hw, hw', k, hk, hk', hp⟩ :=
      split_witness t h ht i j hij.symm he F
    have : IsProper D.down := D.proper F.cover
    have ht' : Function.Injective w := by
      intro a b e
      exact ht ((hw a).symm.trans ((congrArg (· ≫ D.down) e).trans (hw b)))
    obtain ⟨Y, f, v, hf, hv, hv', hi⟩ := ih _ (lt_of_lt_of_le (fewer t w D.down hw i k hk hk') hc)
      (D.down ≫ p) w hw' ht' le_rfl
    refine ⟨Y, f ≫ D.down, v, MarkedChain.step F hd hm D f hw ⟨i, k, hp⟩ hf, fun a => ?_, ?_, hi⟩
    · rw [← Category.assoc, hv, hw]
    rw [Category.assoc]
    exact hv'

open WP.Geometry.Prestable RelativeP1
variable
    (ρ : ℂ[X] →+* R) (x : I → R)
local notation "P" => Line ℂ R ρ
local notation "q" => RelativeP1.toBase ℂ R ρ

omit [Fintype I] in
theorem controlled_model_exists [Finite I] (hx : Function.Injective x) :
    ∃ D : Model ρ x, MarkedChain (q) D.down (points R ρ x) D.marks := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have := line_proper R ρ
  obtain ⟨T, f, t, hf, ht, ha, he⟩ :=
    separate_marked _ (q) _ (points_chart R ρ x) (points_injective R ρ x hx) le_rfl
  have := hf.forget.proper
  exact ⟨⟨T, f, t, hf.forget, ht, ha, distinct_closed R ha he⟩, hf⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree
