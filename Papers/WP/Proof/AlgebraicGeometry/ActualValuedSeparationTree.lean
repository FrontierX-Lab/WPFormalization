import Papers.WP.Proof.AlgebraicGeometry.ActualValuedOrderedTail

/-! Separating marked sections over valuation rings. -/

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

/-- A finite sequence of modifications centered at smooth sections;
the parameters belong to the maximal ideal and are nonzero. -/
inductive Chain : {S Y : Scheme.{0}} → (S ⟶ Spec (CommRingCat.of R)) → (Y ⟶ S) → Prop
  | refl {S : Scheme.{0}} (p : S ⟶ B) : Chain p (𝟙 S)
  | step {S T : Scheme.{0}} {p : S ⟶ B} [IsSeparated p] {s : B ⟶ S}
      (F : AxisChart p s) {d : R} (hd : d ≠ 0) (hm : ¬IsUnit d)
      (D : Patch F.inc F.away.ι (F.projection d)) (f : T ⟶ D.src)
      (h : Chain (D.down ≫ p) f) : Chain p (f ≫ D.down)

theorem Chain.proper {p : S ⟶ B} {f : Y ⟶ S} (h : Chain p f) : IsProper f := by
  induction h with
  | refl => infer_instance
  | step F _ _ D f _ ih =>
    have := D.proper F.cover
    infer_instance

variable [IsDomain R] [ValuationRing R] {I : Type} [Fintype I]
local notation "o" => IsLocalRing.closedPoint R

open Classical in
def conflicts (t : I → (B ⟶ S)) :=
  Finset.univ.filter (fun z : I × I => t z.1 o = t z.2 o)

omit [Algebra ℂ R] in
theorem fewer (t : I → (B ⟶ S)) (w : I → (B ⟶ Y)) (f : Y ⟶ S)
    (h : ∀ i, w i ≫ f = t i) (i k : I) (he : t k o = t i o) (hn : w k o ≠ w i o) :
    (conflicts w).card < (conflicts t).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_def]
  constructor
  · intro z hz
    have e := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← h, ← h]
      exact congrArg f e⟩
  intro hs
  exact hn ((Finset.mem_filter.mp (hs (show (k, i) ∈ conflicts t from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))).2)

theorem separate (n : ℕ) (p : S ⟶ B) [IsSeparated p]
    (t : I → (B ⟶ S)) (h : ∀ k, Nonempty (AxisChart p (t k)))
    (ht : Function.Injective t) (hc : (conflicts t).card ≤ n) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ S) (w : I → (B ⟶ Y)), Chain p f ∧
      (∀ i, w i ≫ f = t i) ∧ (∀ i, Nonempty (AxisChart (f ≫ p) (w i))) ∧
      Function.Injective (fun i => w i o) := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h₀ : Function.Injective (fun i => t i o)
    · exact ⟨S, 𝟙 _, t, Chain.refl _, fun _ => Category.comp_id _,
        by rw [Category.id_comp]; exact h, h₀⟩
    rw [Function.Injective] at h₀
    push Not at h₀
    obtain ⟨j, i, he, hij⟩ := h₀
    let F := (h i).some
    obtain ⟨d, D, w, hd, hm, hw, hw', k, hk, hk'⟩ := split_pair t h ht i j hij.symm he F
    have : IsProper D.down := D.proper F.cover
    have ht' : Function.Injective w := by
      intro a b e
      exact ht ((hw a).symm.trans ((congrArg (· ≫ D.down) e).trans (hw b)))
    obtain ⟨Y, f, v, hf, hv, hv', hi⟩ := ih _ (lt_of_lt_of_le (fewer t w D.down hw i k hk hk') hc)
      (D.down ≫ p) w hw' ht' le_rfl
    refine ⟨Y, f ≫ D.down, v, Chain.step F hd hm D f hf, fun a => ?_, ?_, hi⟩
    · rw [← Category.assoc, hv, hw]
    rw [Category.assoc]
    exact hv'

end WP.AlgebraicGeometry.MarkedCurves.SepTree
