import Papers.WP.Proof.Geometry.ActualGradedProjectiveMixedRatios
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveCoordinateProbeOverlap
import Papers.WP.Proof.Geometry.Node.OriginalMarkedQuadraticTransitions

/-! The actual mixed homogeneous ratio reads as the corresponding
quotient on the same original affine probe. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open WP.Geometry.ProjectiveConicO1 WP.Geometry.OriginalMarkedCartier

namespace WP.AlgebraicGeometry

variable {K A R : Type} [CommRing K] [CommRing A] [CommRing R] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedRing G] (ψ : A →+* R)
variable (a b : A) (ha : a ∈ G 1) (hb : b ∈ G 1) (hψ : IsUnit (ψ a))

private abbrev U := Proj.basicOpen G a
private abbrev e := Proj.basicOpenIsoSpec G a ha Nat.zero_lt_one
private abbrev q := homogeneousCoordinateProbe G ψ a ha Nat.zero_lt_one hψ

private theorem away_toSection_app :
    Proj.awayToSection G a ≫ (Proj.awayι G a ha Nat.zero_lt_one).appLE (U G a) ⊤
        (by
          change ⊤ ≤ Proj.awayι G a ha Nat.zero_lt_one ⁻¹ᵁ Proj.basicOpen G a
          rw [← Proj.opensRange_awayι G a ha Nat.zero_lt_one]
          exact fun x _ => ⟨x, rfl⟩) =
      (Scheme.ΓSpecIso (CommRingCat.of (Away G a))).inv := by
  let Uₐ := U G a
  let i := Proj.awayι G a ha Nat.zero_lt_one
  let E := e G a ha
  have h : ⊤ ≤ i ⁻¹ᵁ Uₐ := by
    change ⊤ ≤ i ⁻¹ᵁ Proj.basicOpen G a
    rw [← Proj.opensRange_awayι G a ha Nat.zero_lt_one]
    exact fun x _ => ⟨x, rfl⟩
  have hU : ⊤ ≤ Uₐ.ι ⁻¹ᵁ Uₐ := fun x _ => x.property
  have he : E.hom ≫ i = Uₐ.ι := by
    change E.hom ≫ E.inv ≫ Uₐ.ι = Uₐ.ι
    rw [Iso.hom_inv_id_assoc]
  have hc : i.appLE Uₐ ⊤ h ≫ E.hom.appTop = Uₐ.topIso.inv := by
    have hc₀ := Scheme.Hom.appLE_comp_appLE E.hom i Uₐ ⊤ ⊤ h le_top
    have hE : ⊤ ≤ (E.hom ≫ i) ⁻¹ᵁ Uₐ := by
      rw [he]
      exact hU
    rw [scheme_appLE_top] at hc₀
    refine hc₀.trans ((scheme_appLE_congr _ _ he Uₐ ⊤ hE hU).trans ?_)
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have happ := Proj.basicOpenToSpec_app_top G a
  change E.hom.appTop =
    (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection G a ≫ Uₐ.topIso.inv at happ
  apply (cancel_mono E.hom.appTop).mp
  rw [Category.assoc, hc, happ, Iso.inv_hom_id_assoc]

/-- On the actual chart probe, the original section `b/a` evaluates
to the unique scalar whose product with the actual denominator is `ψ b`. -/
theorem homogeneousCoordinateProbe_mixedRatio_mul :
    let h : ⊤ ≤ (q G ψ a ha hψ) ⁻¹ᵁ U G a := by
      intro x _
      change x ∈ (q G ψ a ha hψ) ⁻¹ᵁ Proj.basicOpen G a
      rw [← Proj.opensRange_awayι G a ha Nat.zero_lt_one]
      exact ⟨(Spec.map (CommRingCat.ofHom (homogeneousCoordinateRingHom ψ G a hψ))) x, rfl⟩
    ψ a * (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((q G ψ a ha hψ).appLE (U G a) ⊤ h
        (mixedRatioOn G (U G a) a b ha hb le_rfl)) = ψ b := by
  intro h
  let ρ := CommRingCat.ofHom (homogeneousCoordinateRingHom ψ G a hψ)
  let p := Away.mk G ha 1 b (by simpa using hb)
  let i := Proj.awayι G a ha Nat.zero_lt_one
  have hi : ⊤ ≤ i ⁻¹ᵁ U G a := by
    change ⊤ ≤ i ⁻¹ᵁ Proj.basicOpen G a
    rw [← Proj.opensRange_awayι G a ha Nat.zero_lt_one]
    exact fun x _ => ⟨x, rfl⟩
  have hs : mixedRatioOn G (U G a) a b ha hb le_rfl = Proj.awayToSection G a p :=
    WP.Geometry.ThreeChartLineSheaf.res_self _ _ _
  have hc := Scheme.Hom.appLE_comp_appLE (Spec.map ρ) i (U G a) ⊤ ⊤ hi le_top
  rw [scheme_appLE_top] at hc
  change i.appLE (U G a) ⊤ hi ≫ (Spec.map ρ).appTop =
    (q G ψ a ha hψ).appLE (U G a) ⊤ h at hc
  rw [hs, ← hc, CommRingCat.comp_apply]
  have hp := ConcreteCategory.congr_hom (away_toSection_app G a ha) p
  rw [CommRingCat.comp_apply] at hp
  rw [hp]
  let eA := Scheme.ΓSpecIso (CommRingCat.of (Away G a))
  let eR := Scheme.ΓSpecIso (CommRingCat.of R)
  have he : eR.hom ((Spec.map ρ).appTop (eA.inv p)) = ρ p := by
    have h₀ : eR.hom ((Spec.map ρ).appTop (eA.inv p)) = ρ (eA.hom (eA.inv p)) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality ρ) (eA.inv p)
    rw [Iso.inv_hom_id_apply] at h₀
    exact h₀
  change ψ a * eR.hom ((Spec.map ρ).appTop (eA.inv p)) = ψ b
  rw [he]
  have hv := (homogeneousCoordinateRingHom_mk_iff ψ G a hψ ha 1 b (by simpa using hb)
    (ρ p)).mp rfl
  rw [pow_one] at hv
  exact hv.symm

end WP.AlgebraicGeometry
