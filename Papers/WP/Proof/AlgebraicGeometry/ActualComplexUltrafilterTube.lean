import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterRelativeLimit

/-! Extending a property from affine neighbourhoods of a single fibre to nearby fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

open Filter _root_.Topology

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {I : Type} {X W Y : Scheme.{0}} (f : X ⟶ Y) [hp : IsProper f]


variable [IsAffine Y] (q : Y ⟶ pt ℂ) [LocallyOfFiniteType q]
local notation "p" => f ≫ q

theorem tube {L : Filter I} (a : I → Point Y) {v : Point Y} (ha : PointLimit a L v)
    (G : I → Point X → Prop)
    (h : ∀ t : Rational (p), t.val ≫ f = v →
      ∃ (T : Scheme.{0}) (_ : IsAffine T) (u : T ⟶ X) (_ : IsOpenImmersion u) (b : Point T),
      b ≫ u = t.val ∧ ∀ (l : Filter I), l ≤ L → ∀ c : I → Rational (u ≫ p),
        PointLimit (fun i => (c i).val) l b →
        (∀ᶠ i in l, (c i).val ≫ u ≫ f = a i) →
        ∀ᶠ i in l, G i ((c i).val ≫ u)) :
    ∀ᶠ i in L, ∀ t : Rational (p), t.val ≫ f = a i → G i t.val := by
  classical
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hn
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  simp only [not_forall] at hh
  obtain ⟨_,z,_⟩ := hh.exists
  let _ : Nonempty (Rational (p)) := ⟨z⟩
  let b (i : I) := Classical.epsilon (fun t : Rational (p) => t.val ≫ f = a i ∧ ¬ G i t.val)
  have hb : ∀ᶠ i in (l : Filter I), (b i).val ≫ f = a i ∧ ¬ G i (b i).val :=
    hh.mono fun i hi => Classical.epsilon_spec (show ∃ t : Rational (p),
      t.val ≫ f = a i ∧ ¬ G i t.val by
      obtain ⟨t,ht,ht'⟩ := hi
      exact ⟨t,ht,ht'⟩)
  have hp₀ : PointLimit (fun i => (b i).val ≫ f) (l : Filter I) v := by
    intro r
    apply ((ha r).mono_left hl).congr'
    filter_upwards [hb] with i hi
    rw [hi.1]
  obtain ⟨t,ht,he⟩ := relative_limit l f q b v hp₀
  obtain ⟨T,hT,u,hu,y,hy,hy'⟩ := h t ht
  obtain ⟨c,hc,hc'⟩ := he T u y hy
  have hg := hy' l hl c hc (by
    filter_upwards [hc',hb] with i hi hi'
    rw [← Category.assoc,hi,hi'.1])
  obtain ⟨i,hi,h₁,h₂⟩ := (hg.and (hc'.and hb)).exists
  rw [h₁] at hi
  exact h₂.2 hi

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
