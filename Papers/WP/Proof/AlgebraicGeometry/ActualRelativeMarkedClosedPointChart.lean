import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeMarkedStandardNodeChart
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeSchemeClosedFibreChart

/-! The actual relative nodal coordinate diagram through the original marked closed fibre point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

/-- The true augmentation selects a point in the actual closed fibre, and its
projection is the original section over the specified maximal ideal. -/
theorem actualAffineSection_closedFibrePoint_exists
    {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (σ : Spec (CommRingCat.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (m : Ideal R) [m.IsMaximal] :
    let K := R ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    ∃ x : ↥(pullback i f), pullback.snd i f x = σ (⟨m, inferInstance⟩ : PrimeSpectrum R) := by
  intro K i
  let : Field K := Ideal.Quotient.field m
  let t : PrimeSpectrum K := ⟨⊥, by infer_instance⟩
  let s : PrimeSpectrum R := ⟨m, inferInstance⟩
  have ht : i t = s := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk m) ⊥ = m
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hft : i t = f (σ s) := by rw [← Scheme.Hom.comp_apply, hσ, ht]; rfl
  obtain ⟨x, _, hx⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := f) t (σ s) hft
  exact ⟨x, hx⟩

/-- A genuine nodal closed fibre chart through the original marking yields the
actual pointed étale standard node diagram, before taking its expansion. -/
theorem actualRelativeMarkedStandardNodeChart_of_closedFibreNode
    {R : Type} [CommRing R] [IsNoetherianRing R] {X : Scheme.{0}}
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
        ∃ (Z : Scheme) (l : Z ⟶ pullback f v) (τ : Spec B ⟶ Z) (u w : B)
          (n : Z ⟶ Spec (CommRingCat.of (OriginalRing u w))),
          Etale l ∧ Etale n ∧
          l ≫ pullback.snd f v = n ≫ relativeAffineNodeProjection (u * w) ∧
          τ ≫ n = Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom) ∧
          (τ ≫ l) ≫ pullback.fst f v = v ≫ σ := by
  intro K i x c s hs
  let : Field K := Ideal.Quotient.field m
  obtain ⟨C, _, _, h, Z, z, left, right, hc, hl, hr, hy, hGround⟩ :=
    relativeNodeOriginalEtaleChart_of_schemeClosedFibre f m x c
  let j := Spec.map (CommRingCat.ofHom (algebraMap R C))
  let : Etale j := hc
  let : Etale left := hl
  let : Etale right := hr
  exact actualRelativeMarkedStandardNodeChart_exists f σ hσ h j left right hGround s z (hy.trans hs)

end WP.AlgebraicGeometry
