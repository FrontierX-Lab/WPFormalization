import Papers.WP.Proof.Geometry.RelativeProjectiveLineMarkedComplements
import Papers.WP.Proof.Geometry.RelativeProjectiveLineReciprocalMorphisms

/-! The genuine simple-pole point is the entire scheme-theoretic fibre
over the actual infinity mark. The other coordinate chart avoids that mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- A scheme-theoretic zero fibre on the inverse chart is the entire fibre
of the original global map when the alternate open maps to the finite chart. -/
theorem actualRelativeLine_infinityFibre_of_localZero
    (ρ : Polynomial K →+* K) (e : X ⟶ Line K K ρ)
    (A V : X.Opens) (hCover : A ⊔ V = ⊤)
    (a : A.toScheme ⟶ Spec (CommRingCat.of (Polynomial K)))
    (b : V.toScheme ⟶ Spec (CommRingCat.of (Polynomial K)))
    (ha : A.ι ≫ e = a ≫ polynomialChart K K ρ true)
    (hb : V.ι ≫ e = b ≫ polynomialChart K K ρ false)
    (j : Spec (CommRingCat.of K) ⟶ A.toScheme)
    (hJ : IsPullback j (𝟙 _) a (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)))) :
    IsPullback (j ≫ A.ι) (𝟙 _) e (chartMark K K ρ true 0) := by
  let p := chartMark K K ρ true 0
  let z := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  let k := polynomialChart K K ρ true
  have hz : z ≫ k = p := rfl
  have hj : (j ≫ A.ι) ≫ e = (𝟙 _) ≫ p := by
    rw [Category.assoc, ha, ← Category.assoc, hJ.w, Category.assoc, hz]
  let P := pullback e p
  let u : P ⟶ X := pullback.fst e p
  let w : P ⟶ Spec (CommRingCat.of K) := pullback.snd e p
  have hA : Set.range u ⊆ Set.range A.ι := by
    rintro _ ⟨s, rfl⟩
    have hs : u s ∈ A ⊔ V := hCover.symm ▸ Set.mem_univ _
    rcases (show u s ∈ A ∨ u s ∈ V from hs) with hs' | hs'
    · exact ⟨⟨u s, hs'⟩, rfl⟩
    · have hp : p (w s) ∈ (polynomialChart K K ρ false).opensRange := by
        refine ⟨b ⟨u s, hs'⟩, ?_⟩
        have eq₁ := congrArg (fun f : V.toScheme ⟶ Line K K ρ => f ⟨u s, hs'⟩) hb
        have eq₂ := congrArg (fun f : P ⟶ Line K K ρ => f s) (pullback.condition (f := e) (g := p))
        exact eq₁.symm.trans eq₂
      have hno : p (w s) ∈ Set.range p := Set.mem_range_self (w s)
      change p (w s) ∈ Set.range (chartMark K K ρ true 0) at hno
      rw [zero_chartMark_range] at hno
      exact (hno hp).elim
  let v := IsOpenImmersion.lift A.ι u hA
  have hv : v ≫ A.ι = u := IsOpenImmersion.lift_fac _ _ _
  have hv' : v ≫ a = w ≫ z := by
    apply (cancel_mono k).mp
    rw [Category.assoc, ← ha, ← Category.assoc, hv, Category.assoc, hz]
    exact pullback.condition
  let l := pullback.lift (j ≫ A.ι) (𝟙 _) hj
  have hwj : w ≫ j = v := by
    have h := hJ.lift_snd v w hv'
    change hJ.lift v w hv' ≫ (𝟙 _) = w at h
    rw [Category.comp_id] at h
    rw [← h]
    exact hJ.lift_fst _ _ _
  let E : Spec (CommRingCat.of K) ≅ P := {
    hom := l
    inv := w
    hom_inv_id := pullback.lift_snd _ _ _
    inv_hom_id := by
      apply pullback.hom_ext
      · change (w ≫ l) ≫ u = (𝟙 _) ≫ u
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hwj, hv, Category.id_comp]
      · simp [l, w] }
  exact IsPullback.of_iso_pullback ⟨hj⟩ E (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end WP.AlgebraicGeometry.MarkedCurves
