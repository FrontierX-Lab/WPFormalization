import Mathlib.Data.Set.Function

/-! Extension of a genuine dependent section along an injective map. No regularity
outside the image is claimed: the extension is zero there. -/
noncomputable section
namespace WP.DependentSection

universe u v w
variable {A : Type u} {B : Type v} {E : B → Type w} [∀ b, Zero (E b)]

/-- Extend an actual section on an injectively parametrized subset, transporting
in the original fibers by equality, and assigning zero off the image. -/
def extendSection (f : A → B) (_hf : Function.Injective f)
    (s : ∀ a, E (f a)) (b : B) : E b := by
  classical
  exact if h : ∃ a, f a = b then h.choose_spec ▸ s h.choose else 0

lemma extendSection_apply (f : A → B) (hf : Function.Injective f)
    (s : ∀ a, E (f a)) (a : A) : extendSection f hf s (f a) = s a := by
  classical
  unfold extendSection
  split
  · rename_i h
    have ha : h.choose = a := hf h.choose_spec
    have ht (a' : A) (ha' : a' = a) (h' : f a' = f a) : h' ▸ s a' = s a := by
      subst a'
      rfl
    exact ht h.choose ha h.choose_spec
  · rename_i h
    exact False.elim (h ⟨a, rfl⟩)

lemma extendSection_eq_zero_of_not_mem_range (f : A → B) (hf : Function.Injective f)
    (s : ∀ a, E (f a)) (b : B) (hb : b ∉ Set.range f) : extendSection f hf s b = 0 := by
  classical
  unfold extendSection
  exact dite_eq_right hb

lemma extendSection_restrict (f : A → B) (hf : Function.Injective f)
    (s : ∀ a, E (f a)) : (fun a => extendSection f hf s (f a)) = s := by
  funext a
  exact extendSection_apply f hf s a

end WP.DependentSection
