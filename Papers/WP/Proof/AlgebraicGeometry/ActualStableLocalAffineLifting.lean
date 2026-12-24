import Papers.WP.Proof.AlgebraicGeometry.ActualStableLocalAffineSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLocalAffineNodeChart

/-! Affine local existence on every smooth or nodal fibre point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.AffineLift

open WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing

open NodeSectionExpansion

variable {A R B C : Type} [CommRing A] [CommRing R] [CommRing B] [CommRing C]
    {X Y S T : Scheme.{0}}

theorem rational [Algebra A R] (hu : Function.Surjective (algebraMap A R))
    [Subsingleton (Spec (CommRingCat.of R))]
    {K : Type} [Field K] (q : X ⟶ Spec (CommRingCat.of R))
    [Flat q] [LocallyOfFinitePresentation q]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)}
    (u : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (hb : b ≫ u = 𝟙 _)
    (hn : AtWorstNodal (pullback.snd q b)) (x : X) : At (Spec.algebraMap A R) q x := by
  obtain ⟨m, hm, ⟨t, _⟩, ⟨w, hw⟩, h⟩ := PencilGrad.nodal_quotient q u hb hn
  let : m.IsMaximal := hm
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let i := sp (Ideal.Quotient.mk m)
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := q) t x
    (Subsingleton.elim _ _)
  rcases h z with hs | hn'
  · have hs' := PencilGrad.smooth_at_rational_fibre q w hw z hs
    change pullback.snd i q z ∈ q.smoothLocus at hs'
    rw [hz] at hs'
    obtain ⟨L, j, v, hv, hj, hd⟩ :=
      actualSmoothRelativeDimensionOne_neighbourhood_of_fibre q i x z hz hs' hs
    exact covers j v hv (smooth_chart hu (j ≫ q) v)
  obtain ⟨B, _, _, a, Z, v, j, n, hB, hj, he, hv, hp⟩ :=
    relativeNodeOriginalEtaleChart_of_schemeClosedFibre_arbitraryBase q m z (Classical.choice hn')
  apply covers j v (hv.trans hz)
  rw [hp]
  exact node_chart hu hB n v

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.AffineLift

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

theorem local_affine_lifting : LocalAffineLifting := by
  intro A _ _ _ σ ρ hρ x _ hm _ X _ q _ _ hn z
  let I := Ideal.span ({x} : Set A)
  have hs : Function.Surjective ρ := fun c => ⟨σ c, DFunLike.congr_fun hρ c⟩
  have hI : I ≤ IsLocalRing.maximalIdeal A := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  let : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (hI.trans_lt (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  let : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let : Subsingleton (Spec (CommRingCat.of (A ⧸ I))) :=
    Ring.KrullDimLE.subsingleton_primeSpectrum _
  let u := Ideal.Quotient.lift I ρ (show I ≤ RingHom.ker ρ by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hs)]
    exact hI)
  let t := (Ideal.Quotient.mk I).comp σ
  have he : sp u ≫ sp t = 𝟙 _ := by
    rw [← sp_comp, show u.comp t = RingHom.id ℂ from hρ]
    exact Spec.map_id _
  exact AffineLift.rational (A := A) (R := A ⧸ I) Ideal.Quotient.mk_surjective q (sp t) he
    (hn ℂ (sp u)) z

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
