import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Logic.Equiv.Option

/-! The usual disjoint-union measurable structure on Option, needed by the
literal finite-address lookup. It does not choose a probability law. -/
noncomputable section
namespace WP.V5.Brownian.BC.CodeCoordinates
open MeasureTheory
universe u v

instance optionMeasurableSpace {A : Type u} [MeasurableSpace A] : MeasurableSpace (Option A) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0} A) inferInstance

def optionSumEquiv (A : Type u) [MeasurableSpace A] : Option A ≃ᵐ A ⊕ PUnit where
  toEquiv := Equiv.optionEquivSumPUnit.{0} A
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    rw [measurable_comap_iff]
    simpa using (measurable_id : Measurable (id : A ⊕ PUnit → A ⊕ PUnit))

@[fun_prop] theorem measurable_some {A : Type u} [MeasurableSpace A] :
    Measurable (some : A → Option A) := by
  rw [measurable_comap_iff]
  exact measurable_inl

@[fun_prop] theorem measurable_option_rec {A : Type u} {B : Type v}
    [MeasurableSpace A] [MeasurableSpace B] (b : B) (f : A → B) (hf : Measurable f) :
    Measurable (Option.rec b f) := by
  apply (optionSumEquiv A).symm.measurable_comp_iff.mp
  exact hf.sumElim measurable_const

@[fun_prop] theorem measurable_option_map {A : Type u} {B : Type v}
    [MeasurableSpace A] [MeasurableSpace B] {f : A → B} (hf : Measurable f) :
    Measurable (Option.map f) := by
  convert measurable_option_rec none (fun a => some (f a)) (measurable_some.comp hf) using 1
  funext q
  cases q <;> rfl

@[fun_prop] theorem measurable_option_bind {A : Type u} {B : Type v}
    [MeasurableSpace A] [MeasurableSpace B] {f : A → Option B} (hf : Measurable f) :
    Measurable (fun q : Option A => q.bind f) := by
  convert measurable_option_rec none f hf using 1
  funext q
  cases q <;> rfl

theorem measurable_prod_sum {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (f : A × (B ⊕ C) → D)
    (hl : Measurable (fun q : A × B => f (q.1,Sum.inl q.2)))
    (hr : Measurable (fun q : A × C => f (q.1,Sum.inr q.2))) : Measurable f := by
  apply (MeasurableEquiv.prodSumDistrib A B C).symm.measurable_comp_iff.mp
  exact hl.sumElim hr

theorem measurable_prod_option {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (f : A × Option B → C)
    (hn : Measurable (fun a => f (a,none)))
    (hs : Measurable (fun q : A × B => f (q.1,some q.2))) : Measurable f := by
  apply ((MeasurableEquiv.refl A).prodCongr (optionSumEquiv B).symm).measurable_comp_iff.mp
  apply measurable_prod_sum
  · exact hs
  · exact hn.comp measurable_fst

end WP.V5.Brownian.BC.CodeCoordinates
