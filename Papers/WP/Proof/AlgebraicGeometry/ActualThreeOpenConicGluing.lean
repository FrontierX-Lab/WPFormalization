import Papers.WP.Proof.AlgebraicGeometry.ActualConicLiftOnCharts

/-! Gluing on three opens whose two outer members meet only inside the middle open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {U V W X Y H H' : Scheme.{0}}

private def charts (U V W : Scheme.{0}) : Fin 3 → Scheme.{0}
  | 0 => U
  | 1 => V
  | 2 => W

private def arrows (a : U ⟶ X) (b : V ⟶ X) (c : W ⟶ X) : ∀ i : Fin 3, charts U V W i ⟶ X
  | 0 => a
  | 1 => b
  | 2 => c

variable (a : U ⟶ X) (b : V ⟶ X) (c : W ⟶ X)
  [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c]

private def cover (hc : ∀ x : X, x ∈ Set.range a ∨ x ∈ Set.range b ∨ x ∈ Set.range c) :
    X.OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 3) (charts U V W) (arrows a b c) (by
    intro x
    rcases hc x with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    exact ⟨2, h⟩) (by
    intro i
    fin_cases i
    · exact ‹IsOpenImmersion a›
    · exact ‹IsOpenImmersion b›
    exact ‹IsOpenImmersion c›)

theorem ext_three (hc : ∀ x : X, x ∈ Set.range a ∨ x ∈ Set.range b ∨ x ∈ Set.range c)
    {f g : X ⟶ Y} (ha : a ≫ f = a ≫ g) (hb : b ≫ f = b ≫ g) (hd : c ≫ f = c ≫ g) : f = g := by
  apply Scheme.Cover.hom_ext (cover a b c hc)
  change ∀ i : Fin 3, arrows a b c i ≫ f = arrows a b c i ≫ g
  intro i
  fin_cases i
  · exact ha
  · exact hb
  exact hd

private def Agree (a : U ⟶ X) (b : V ⟶ X) (f : U ⟶ Y) (g : V ⟶ Y) : Prop :=
  ∀ ⦃T : Scheme.{0}⦄ (s : T ⟶ U) (t : T ⟶ V), s ≫ a = t ≫ b → s ≫ f = t ≫ g

omit [IsOpenImmersion a] [IsOpenImmersion b] in
private theorem agree_of_pullback {i : H ⟶ U} {j : H ⟶ V} (hp : IsPullback i j a b)
    (f : U ⟶ Y) (g : V ⟶ Y) (h : i ≫ f = j ≫ g) : Agree a b f g := by
  intro T s t he
  have hk := congrArg (fun u => hp.lift s t he ≫ u) h
  simpa only [← Category.assoc, IsPullback.lift_fst, IsPullback.lift_snd] using hk

omit [IsOpenImmersion b] [IsOpenImmersion c] in
private theorem outside (hd : Set.range b ∩ Set.range c ⊆ Set.range a)
    (f : U ⟶ Y) (g : V ⟶ Y) (k : W ⟶ Y)
    (hab : Agree a b f g) (hac : Agree a c f k) : Agree b c g k := by
  intro T s t he
  have hs : Set.range (s ≫ b) ⊆ Set.range a := by
    rintro _ ⟨x, rfl⟩
    apply hd
    exact ⟨⟨s x, rfl⟩, ⟨t x, congrArg (fun m => m x) he.symm⟩⟩
  let u := IsOpenImmersion.lift a (s ≫ b) hs
  have hu : u ≫ a = s ≫ b := IsOpenImmersion.lift_fac _ _ _
  exact (hab u s hu).symm.trans (hac u t (hu.trans he))

/-- Two matching conditions suffice for the actual three-open cover. -/
theorem glue_three (hc : ∀ x : X, x ∈ Set.range a ∨ x ∈ Set.range b ∨ x ∈ Set.range c)
    (hd : Set.range b ∩ Set.range c ⊆ Set.range a)
    {i : H ⟶ U} {j : H ⟶ V} {i' : H' ⟶ U} {j' : H' ⟶ W}
    (hp : IsPullback i j a b) (hp' : IsPullback i' j' a c)
    (f : U ⟶ Y) (g : V ⟶ Y) (k : W ⟶ Y)
    (h : i ≫ f = j ≫ g) (h' : i' ≫ f = j' ≫ k) :
    ∃ l : X ⟶ Y, a ≫ l = f ∧ b ≫ l = g ∧ c ≫ l = k := by
  have hab := agree_of_pullback a b hp f g h
  have hac := agree_of_pullback a c hp' f k h'
  have hbc := outside a b c hd f g k hab hac
  have hall (l m : Fin 3) : Agree (arrows a b c l) (arrows a b c m)
      (arrows f g k l) (arrows f g k m) := by
    fin_cases l <;> fin_cases m
    · exact fun {_} s t h => congrArg (fun u => u ≫ f) ((cancel_mono a).mp h)
    · exact hab
    · exact hac
    · exact fun {_} s t h => (hab t s h.symm).symm
    · exact fun {_} s t h => congrArg (fun u => u ≫ g) ((cancel_mono b).mp h)
    · exact hbc
    · exact fun {_} s t h => (hac t s h.symm).symm
    · exact fun {_} s t h => (hbc t s h.symm).symm
    exact fun {_} s t h => congrArg (fun u => u ≫ k) ((cancel_mono c).mp h)
  let C := cover a b c hc
  have hw (l m : C.I₀) : pullback.fst (C.f l) (C.f m) ≫ arrows f g k l =
      pullback.snd (C.f l) (C.f m) ≫ arrows f g k m :=
    hall l m _ _ pullback.condition
  exact ⟨C.glueMorphisms (arrows f g k) hw, C.ι_glueMorphisms _ _ (0 : Fin 3),
    C.ι_glueMorphisms _ _ (1 : Fin 3), C.ι_glueMorphisms _ _ (2 : Fin 3)⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
