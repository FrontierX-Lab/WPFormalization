import Papers.WP.Proof.AlgebraicGeometry.ActualIrrelevantTorsionQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualHomogeneousIdealQuotientGrading
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSurjectiveGradedClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! The original projective scheme is unchanged by killing power torsion
for its irrelevant ideal, including all its affine chart rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

namespace WP.AlgebraicGeometry

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private theorem away_val_map (q : 𝒜 →+*ᵍ ℬ) {s : A} {d : ℕ} (hs : s ∈ 𝒜 d)
    (a : Away 𝒜 s) :
    (Away.map q s a).val =
      IsLocalization.Away.map (Localization.Away s) (Localization.Away (q s))
        q.toRingHom s a.val := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 hs a
  rw [Away.map_mk, Away.val_mk, Away.val_mk]
  simp [IsLocalization.Away.map, Localization.mk_eq_mk', IsLocalization.map_mk']

private theorem away_bijective (q : 𝒜 →+*ᵍ ℬ) (hq : Function.Surjective q)
    {s : A} {d : ℕ} (hs : s ∈ 𝒜 d)
    (hLoc : Function.Injective
      (IsLocalization.Away.map (Localization.Away s) (Localization.Away (q s)) q.toRingHom s)) :
    Function.Bijective (Away.map q s) := by
  constructor
  · intro a b hab
    have hVal := congrArg HomogeneousLocalization.val hab
    rw [away_val_map q hs a, away_val_map q hs b] at hVal
    exact HomogeneousLocalization.val_injective (Submonoid.powers s) (hLoc hVal)
  · intro b
    obtain ⟨n, t, ht, rfl⟩ := Away.mk_surjective ℬ (q.2 hs) b
    obtain ⟨a, rfl⟩ := hq t
    let r := DirectSum.decompose 𝒜 a (n • d)
    have hr : q (r : A) = q a := by
      change q (DirectSum.decompose 𝒜 a (n • d) : A) = q a
      rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ ht]
    exact ⟨Away.mk 𝒜 hs n r r.property, by simp only [Away.map_mk, hr]⟩

private theorem actualProj_map_isIso_of_away_bijective
    (q : 𝒜 →+*ᵍ ℬ)
    (hq : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map q)
    (hAway : ∀ (d : ℕ) (s : A), 0 < d → s ∈ 𝒜 d → Function.Bijective (Away.map q s)) :
    IsIso (Proj.map q hq) := by
  let C := (Proj.affineOpenCover 𝒜).openCover
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms Scheme) C).mpr ?_
  intro t
  let d : ℕ := t.1
  let s : A := t.2
  have hd : 0 < d := t.1.2
  have hs : s ∈ 𝒜 d := t.2.2
  let j := Proj.awayι 𝒜 s hs hd
  let i := Proj.awayι ℬ (q s) (q.2 hs) hd
  let g := Spec.map (CommRingCat.ofHom (Away.map q s))
  have H : IsPullback g i j (Proj.map q hq) := by
    apply IsOpenImmersion.isPullback
    · exact Proj.awayι_comp_map q hq hd s hs
    · rw [Proj.opensRange_awayι, Proj.map_preimage_basicOpen, Proj.opensRange_awayι]
  change (MorphismProperty.isomorphisms Scheme) (pullback.snd (Proj.map q hq) j)
  rw [← H.flip.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.isomorphisms Scheme)]
  exact isIso_SpecMap_iff.mpr (hAway d s hd hs)

/-- The actual graded ideal of irrelevant power torsion. -/
def actualProjIrrelevantTorsionIdeal (𝒜 : ℕ → σ) [GradedRing 𝒜] : HomogeneousIdeal 𝒜 :=
  ⟨actualIdealPowerTorsion (HomogeneousIdeal.irrelevant 𝒜).toIdeal,
    actualIdealPowerTorsion_isHomogeneous 𝒜 (HomogeneousIdeal.irrelevant 𝒜).toIdeal
      (HomogeneousIdeal.irrelevant 𝒜).isHomogeneous⟩

/-- The literal Proj morphism for the homogeneous quotient by irrelevant
power torsion is an isomorphism over the original Proj. -/
theorem actualProj_irrelevantTorsionQuotient_isIso [IsNoetherianRing A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    IsIso (actualProjMapOfSurjective
      (actualHomogeneousQuotientMk 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜))
      Ideal.Quotient.mk_surjective) := by
  let J := (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  let I := actualProjIrrelevantTorsionIdeal 𝒜
  let q := actualHomogeneousQuotientMk 𝒜 I
  unfold actualProjMapOfSurjective
  apply actualProj_map_isIso_of_away_bijective
  intro d s hd hs
  have hsJ : s ∈ J := HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hs
  exact away_bijective q Ideal.Quotient.mk_surjective hs
    (actualIdealPowerTorsion_awayEquiv J hsJ).injective

end WP.AlgebraicGeometry
