import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationJetInjective

/-! Detect zero jets of actual homogeneous sections in a new frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open Coefficients

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
    {ι κ : Type} (O : ι → X.Opens) (F : Frames M O)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (T : κ → Y.Opens) (H : Frames N T)
    (hO : iSup O = ⊤) (hT : iSup T = ⊤)
    {i : ι} {j : κ} {U : X.Opens} {V : Y.Opens}
    (hi : U ≤ O i) (k : V ≤ f ⁻¹ᵁ U) (hj : V ≤ T j)

theorem detect_jet {R S : Type} [CommRing R] [CommRing S]
    (p : X ⟶ pt R) (q : Y ⟶ pt S) (t : Γ(X,U)) (v : Γ(Y,V))
    (hv : IsLeftRegular v)
    (e : ∃ u : Γ(Y,V)ˣ, f.appLE U V k t = v * u)
    (h : ∀ a, v ∣ f.appLE U V k a → t ∣ a)
    (d : ℕ) (x : actualAffineSectionRing p O (change O F))
    (hx : x ∈ actualAffineSectionRing_grade p O (change O F) d) :
    jet T H q hj v d
        (actualRankOneSectionRing_groundPullbackToFrames O F T H p q f b hO hT x) = 0 ↔
      jet O F p hi t d x = 0 := by
  obtain ⟨u,hu⟩ := e
  change Ideal.Quotient.mk (Ideal.span {v ^ d})
    (coord T H hj (actualRankOneSectionRing_pullbackToFrames O F f b hO T H hT x)) = 0 ↔
      Ideal.Quotient.mk (Ideal.span {t ^ d}) (coord O F hi x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton,pulled_value O F f b hO T H hT hi k hj d x hx]
  exact detect_monomial (f.appLE U V k).hom t v u
    (multiplier O F f b hO T H hi k hj) hv hu h d _

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
