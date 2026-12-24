import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeMarkedStandardNodeExpansion
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeSchemeClosedFibreChart

/-! The original nodal section of a flat curve has its actual proper expansion on a pointed étale chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

/-- A genuine original section through a node of the closed fibre admits the actual marked
proper expansion on an étale source chart, after pointed étale change of base. -/
theorem actualRelativeMarkedExpansion_of_closedFibreNode
    {R : Type} [CommRing R] [IsNoetherianRing R] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] [LocallyOfFiniteType f]
    (σ : Spec (CommRingCat.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
    (m : Ideal R) [m.IsMaximal] :
    let K := R ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    ∀ (x : ↥(pullback i f)), NodeNeighbourhood (pullback.fst i f) x →
      ∀ (s : Spec (CommRingCat.of R)), pullback.snd i f x = σ s →
      ∃ (B : CommRingCat) (v : Spec B ⟶ Spec (CommRingCat.of R)) (t : Spec B),
        Etale v ∧ v t = s ∧
        ∃ (Z E : Scheme) (l : Z ⟶ pullback f v) (k : E ⟶ Z) (μ : Spec B ⟶ E),
          let p := k ≫ l ≫ pullback.snd f v
          Etale l ∧ IsProper k ∧ Flat p ∧ LocallyOfFinitePresentation p ∧
            (μ ≫ k ≫ l) ≫ pullback.fst f v = v ≫ σ ∧
            Nonempty (SmoothSectionNeighbourhood p μ) := by
  intro K i x c s hs
  let : Field K := Ideal.Quotient.field m
  obtain ⟨C, _, _, h, Y, y, left, right, hc, hl, hr, hy, hGround⟩ :=
    relativeNodeOriginalEtaleChart_of_schemeClosedFibre f m x c
  let j := Spec.map (CommRingCat.ofHom (algebraMap R C))
  let : Etale j := hc
  let : Etale left := hl
  let : Etale right := hr
  obtain ⟨B, v, t, hv, ht, Z, l, τ, u, w, n, hl, hn, hBase, hMark, hOrig⟩ :=
    actualRelativeMarkedStandardNodeChart_exists f σ hσ h j left right hGround s y (hy.trans hs)
  let : Etale n := hn
  obtain ⟨E, k, μ, hp, hF, hFinite, hμ, hSmooth⟩ :=
    actualRelativeMarkedStandardNodeExpansion_exists f v l τ u w n hBase hMark
  refine ⟨B, v, t, hv, ht, Z, E, l, k, μ, hl, hp, hF, hFinite, ?_, hSmooth⟩
  rw [← Category.assoc μ, hμ]
  exact hOrig

end WP.AlgebraicGeometry
