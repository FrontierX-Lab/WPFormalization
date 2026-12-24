import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneEquationLifts

/-! A regular denominator nonzero at the prescribed point, and a polynomial
cross-multiplication identity on every fibre where the four equations give
disjoint split cuts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

open WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

variable {u : ℕ}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    (φ : R →+* ℂ) (σ : ringOf F →+* ringOf G)
    (hσ : ∀ c, σ (algebraMap R (ringOf F) c) = algebraMap ℂ (ringOf G) (φ c))
    {f : SectionBasis F 5 s} {j : SectionBasis F 6 t} {a₈ : SectionBasis F 8 u}
    {f' : SectionBasis G 5 s} {j' : SectionBasis G 6 t} {b₈ : SectionBasis G 8 u}
    {d₂ d₃ d₄ : ℕ}
    {x₂ : SectionBasis F 2 d₂} {x₃ : SectionBasis F 3 d₃} {x₄ : SectionBasis F 4 d₄}
    {y₂ : SectionBasis G 2 d₂} {y₃ : SectionBasis G 3 d₃} {y₄ : SectionBasis G 4 d₄}
    (hf : ∀ i, σ (f.val i) = f'.val i) (hj : ∀ i, σ (j.val i) = j'.val i)
    (ha : ∀ i, σ (a₈.val i) = b₈.val i)
    (h₂ : ∀ i, σ (x₂.val i) = y₂.val i) (h₃ : ∀ i, σ (x₃.val i) = y₃.val i)
    (h₄ : ∀ i, σ (x₄.val i) = y₄.val i)
    {p : Data ⟨_, _, _, y₂, y₃, y₄⟩ k m} {H : Cut G 3 l} {I : Cut G 2 b}

include hσ hf hj ha h₂ h₃ h₄

theorem at_centre (hz : Function.Surjective φ) (h : p.Allowed H I) :
    ∃ L : Terms F k m, L.reads σ p H I ∧
      φ (below f j a₈ L.v L.v' L.w L.w' ⟨_,_,_,x₂,x₃,x₄⟩ L.c L.q L.h L.i) ≠ 0 := by
  obtain ⟨L,hL,a₁,a₂,a₃,a₄⟩ := lift_terms φ σ hσ hz h₂ h₃ hf hj p H I
  refine ⟨L,hL,?_⟩
  obtain ⟨ec,eq,eh,ei⟩ := hL
  rw [below_specialize (y₃ := y₃) φ σ hσ hf hj ha L.hv L.hv' L.hw L.hw'
    L.hc L.hq L.hh L.hi h₂ h₄, ec, eq, eh, ei, a₁, a₂, a₃, a₄]
  exact below_ne f' j' b₈ h

theorem at_fibre (L : Terms F k m) (h : p.Allowed H I) (hL : L.reads σ p H I) :
    ((p.adjust * incoming h : ℂˣ) : ℂ) *
      φ (below f j a₈ L.v L.v' L.w L.w' ⟨_,_,_,x₂,x₃,x₄⟩ L.c L.q L.h L.i) =
      φ (above f j a₈ L.v L.v' L.w L.w' ⟨_,_,_,x₂,x₃,x₄⟩ L.c L.q L.h L.i) := by
  obtain ⟨ec,eq,eh,ei⟩ := hL
  rw [below_specialize (y₃ := y₃) φ σ hσ hf hj ha L.hv L.hv' L.hw L.hw'
    L.hc L.hq L.hh L.hi h₂ h₄,
    above_specialize (y₂ := y₂) (y₄ := y₄) φ σ hσ hf hj ha L.hv L.hv' L.hw L.hw'
      L.hc L.hq L.hh L.hi h₃, ec, eq, eh, ei]
  have h5 := (grade_specialization φ σ hσ hf).1
  have h6 := (grade_specialization φ σ hσ hj).1
  exact corrected f' j' b₈ _ _ _ _ h (fun i => h5 _ (L.hv i)) (fun i => h6 _ (L.hv' i))
    (fun i => h5 _ (L.hw i)) (fun i => h6 _ (L.hw' i))

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
