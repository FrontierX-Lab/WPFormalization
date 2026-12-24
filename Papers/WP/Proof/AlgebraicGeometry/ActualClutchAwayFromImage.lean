import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDropSystem
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRetainedEquivalence

/-! A cancellation property away from the image of a marked section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

def Away (f : X ⟶ Y) (s : S ⟶ Y) : Prop :=
  ∀ ⦃W : Scheme.{0}⦄ (a b : W ⟶ X), a ≫ f = b ≫ f →
    (∀ w : W, f (a w) ∉ Set.range s) → a = b

variable {f : X ⟶ Y} {s : S ⟶ Y}

theorem Away.of_restriction (B : Y.Opens) (hB : ∀ y, y ∉ Set.range s → y ∈ B)
    (h : Mono (f ∣_ B)) : Away f s := by
  intro W a b he ha
  let lift (c : W ⟶ X) (hc : ∀ w : W, f (c w) ∉ Set.range s) :=
    IsOpenImmersion.lift (f ⁻¹ᵁ B).ι c (by
      rintro _ ⟨w,rfl⟩
      exact ⟨⟨c w,hB _ (hc w)⟩,rfl⟩)
  have fac (c : W ⟶ X) (hc : ∀ w : W, f (c w) ∉ Set.range s) :
      lift c hc ≫ (f ⁻¹ᵁ B).ι = c := IsOpenImmersion.lift_fac _ _ _
  have hb : ∀ w : W, f (b w) ∉ Set.range s := by
    intro w
    change (b ≫ f) w ∉ _
    rw [← he]
    exact ha w
  have eq : lift a ha = lift b hb := by
    apply (cancel_mono (f ∣_ B)).mp
    apply (cancel_mono B.ι).mp
    rw [Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc, fac a ha,
      ← Category.assoc, fac b hb, he]
  exact (fac a ha).symm.trans ((congrArg (· ≫ (f ⁻¹ᵁ B).ι) eq).trans (fac b hb))

theorem Away.mono (h : Away f s) (B : Y.Opens) (hB : ∀ y ∈ B, y ∉ Set.range s) :
    Mono (f ∣_ B) := by
  constructor
  intro W a b he
  apply (cancel_mono (f ⁻¹ᵁ B).ι).mp
  apply h
  · rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, he,
      Category.assoc]
  exact fun w => hB _ (a w).property

theorem Away.restrict {k : U ⟶ V} {r : S ⟶ V} (h : Away k r)
    (i : X ⟶ U) [Mono i] (l : Y ⟶ V) (hl : Function.Injective l)
    (e : f ≫ l = i ≫ k) (hs : s ≫ l = r) : Away f s := by
  intro W a b he ha
  apply (cancel_mono i).mp
  apply h
  · rw [Category.assoc, Category.assoc, ← e, ← Category.assoc, he, Category.assoc]
  rintro w ⟨z,hz⟩
  apply ha w
  refine ⟨z,hl ?_⟩
  change (s ≫ l) z = (f ≫ l) (a w)
  rw [hs, e]
  exact hz

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
