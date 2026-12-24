import Papers.WP.Proof.AlgebraicGeometry.ActualValuedThreeTransport

/-! The two geometric possibilities for the contraction on a smoothing chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

namespace Triples

variable {S Y U V L C : Scheme.{0}} {I : Type}

/-- The local contraction is either bijective or contracts one marked tail. -/
def Shape (m : C ⟶ L) (a b : C) : Prop :=
  Function.Surjective m ∧ (Function.Injective m ∨ ∃ c : L,
    (∀ x y, m x = m y → m x ≠ c → x = y) ∧
    let E := m ⁻¹' {c}
    E ∈ irreducibleComponents C ∧
    (∃ W ∈ irreducibleComponents C, W ≠ E ∧ ∃ z, z ∈ W ∧ z ∈ E) ∧
    a ≠ b ∧ a ∈ E ∧ b ∈ E ∧
    (∀ W ∈ irreducibleComponents C, a ∈ W → W = E) ∧
    (∀ W ∈ irreducibleComponents C, b ∈ W → W = E))

variable {f : Y ⟶ S} {m : C ⟶ L} {j : V ⟶ Y} {a : V ⟶ C} {h : U ⟶ L}
    {p : V ⟶ U} {l : U ⟶ S} [IsOpenImmersion l] [IsOpenImmersion h]

/-- Separate the case outside the modified open, where the fibre consists
of exactly one point. -/
def Outside (f : Y ⟶ S) (l : U ⟶ S) : Prop :=
  ∀ x, x ∈ Set.range l ∨ ∃ y, f y = x ∧ ∀ z, f z = x → y = z

theorem compare (hj : IsPullback j p f l) (ha : IsPullback a p m h) (hc : Outside f l)
    {w : I → Y} {i k : I} {u v : V}
    (hu : j u = w i) (hv : j v = w k) (hm : Shape m (a u) (a v)) :
    Function.Surjective f ∧ Exceptional f w := by
  have ej : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  have ea : IsOpenImmersion a := MorphismProperty.of_isPullback ha.flip inferInstance
  constructor
  · intro x
    rcases hc x with ⟨r, rfl⟩ | ⟨y, hy, _⟩
    · obtain ⟨z, hz⟩ := hm.1 (h r)
      obtain ⟨t, _, ht⟩ := Scheme.exists_preimage_of_isPullback ha z r hz
      exact ⟨j t, (congrArg (fun b => b t) hj.w).trans (congrArg l ht)⟩
    exact ⟨y, hy⟩
  intro y z hyz
  rcases hc (f y) with ⟨r, hr⟩ | ⟨t, _, ht⟩
  · obtain ⟨y', hy, hy'⟩ := Scheme.exists_preimage_of_isPullback hj y r hr.symm
    obtain ⟨z', hz, hz'⟩ := Scheme.exists_preimage_of_isPullback hj z r (hyz.symm.trans hr.symm)
    have he : m (a y') = m (a z') := (congrArg (fun b => b y') ha.w).trans
      ((congrArg h (hy'.trans hz'.symm)).trans (congrArg (fun b => b z') ha.w.symm))
    have hinj : a y' = a z' → y = z :=
      fun q => hy.symm.trans ((congrArg j (a.isOpenEmbedding.injective q)).trans hz)
    rcases hm.2 with hi | ⟨c, hf, hE, ⟨W, hW, hn, b, hb, hb'⟩, huv, h₁, h₂, h₃, h₄⟩
    · exact Or.inl (hinj (hi he))
    by_cases hh : m (a y') = c
    · have hb₀ : m b = h r := (show m b = c from hb').trans (hh.symm.trans
        ((congrArg (fun z => z y') ha.w).trans (congrArg h hy')))
      obtain ⟨t, ht, _⟩ := Scheme.exists_preimage_of_isPullback ha b r hb₀
      obtain ⟨Z, hZ, htr, hm'⟩ := tail a.isOpenEmbedding j.isOpenEmbedding hE hW
        (show a t ∈ _ from ht.symm ▸ hb') (ht.symm ▸ hb) h₁ h₂ huv
        (fun q => hn (h₃ W hW q)) (fun q => hn (h₄ W hW q)) hu hv
      exact Or.inr ⟨Z, hZ, hy ▸ hm' y' hh, htr⟩
    exact Or.inl (hinj (hf _ _ he hh))
  exact Or.inl ((ht y rfl).symm.trans (ht z hyz.symm))

end Triples

end WP.AlgebraicGeometry.MarkedCurves.SepTree
