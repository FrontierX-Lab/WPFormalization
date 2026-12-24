import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! A graded split quotient induces a genuine closed immersion of Proj schemes.
The section is used to lift homogeneous numerators and denominators. -/
noncomputable section
namespace WP.Geometry.SplitGradedProj
open AlgebraicGeometry CategoryTheory Topology HomogeneousIdeal HomogeneousLocalization

universe u
variable {A B σ τ : Type u} [CommRing A] [CommRing B]
variable [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
variable {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
variable (f : 𝒜 →+*ᵍ ℬ) (s : ℬ →+*ᵍ 𝒜) (hs : ∀ b, f (s b) = b)

include s hs

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
theorem surjective : Function.Surjective f := fun b => ⟨s b, hs b⟩

theorem relevant : irrelevant ℬ ≤ (irrelevant 𝒜).map f := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn b hb
  rw [← hs b]
  exact Ideal.mem_map_of_mem f
    (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn (s.map_mem hb))

private theorem comap_map (p : ProjectiveSpectrum 𝒜)
    (hk : RingHom.ker f.toRingHom ≤ p.asHomogeneousIdeal.toIdeal) :
    (p.asHomogeneousIdeal.map f).comap f = p.asHomogeneousIdeal := by
  apply HomogeneousIdeal.ext
  change Ideal.comap f (Ideal.map f p.asHomogeneousIdeal.toIdeal) = _
  rw [Ideal.comap_map_of_surjective f (surjective f s hs)]
  exact sup_of_le_left hk

def liftPoint (p : ProjectiveSpectrum 𝒜)
    (hk : RingHom.ker f.toRingHom ≤ p.asHomogeneousIdeal.toIdeal) : ProjectiveSpectrum ℬ where
  asHomogeneousIdeal := p.asHomogeneousIdeal.map f
  isPrime := Ideal.map_isPrime_of_surjective (surjective f s hs) hk
  not_irrelevant_le h := by
    apply p.not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le]
    intro n hn a ha
    have hm : f a ∈ p.asHomogeneousIdeal.map f :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem ℬ hn (f.map_mem ha))
    have hc := comap_map f s hs p hk
    change a ∈ (p.asHomogeneousIdeal.map f).comap f at hm
    rwa [hc] at hm

@[simp] theorem comap_liftPoint (p : ProjectiveSpectrum 𝒜)
    (hk : RingHom.ker f.toRingHom ≤ p.asHomogeneousIdeal.toIdeal) :
    ProjectiveSpectrum.comap f (relevant f s hs) (liftPoint f s hs p hk) = p := by
  apply ProjectiveSpectrum.ext
  exact comap_map f s hs p hk

theorem comap_injective : Function.Injective (ProjectiveSpectrum.comap f (relevant f s hs)) := by
  intro p q hpq
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  apply Ideal.comap_injective_of_surjective f (surjective f s hs)
  exact congrArg (fun p : ProjectiveSpectrum 𝒜 => p.asHomogeneousIdeal.toIdeal) hpq

theorem range_comap : Set.range (ProjectiveSpectrum.comap f (relevant f s hs)) =
    ProjectiveSpectrum.zeroLocus 𝒜 (RingHom.ker f.toRingHom) := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩ a ha
    change f a ∈ q.asHomogeneousIdeal
    change f a = 0 at ha
    rw [ha]
    exact q.asHomogeneousIdeal.zero_mem
  · intro hp
    exact ⟨liftPoint f s hs p hp, comap_liftPoint f s hs p hp⟩

theorem image_zeroLocus (t : Set B) :
    ProjectiveSpectrum.comap f (relevant f s hs) '' ProjectiveSpectrum.zeroLocus ℬ t =
      ProjectiveSpectrum.zeroLocus 𝒜 (f ⁻¹' t ∪ RingHom.ker f.toRingHom) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩ a (ha | ha)
    · exact hq ha
    · change f a ∈ q.asHomogeneousIdeal
      change f a = 0 at ha
      rw [ha]
      exact q.asHomogeneousIdeal.zero_mem
  · intro hp
    have hk : RingHom.ker f.toRingHom ≤ p.asHomogeneousIdeal.toIdeal :=
      fun a ha => hp (Or.inr ha)
    refine ⟨liftPoint f s hs p hk, ?_, comap_liftPoint f s hs p hk⟩
    intro b hb
    have hsb : s b ∈ p.asHomogeneousIdeal := hp (Or.inl (by
      change f (s b) ∈ t
      rw [hs]
      exact hb))
    change b ∈ Ideal.map f p.asHomogeneousIdeal.toIdeal
    simpa only [hs] using Ideal.mem_map_of_mem f hsb

theorem comap_isClosedEmbedding :
    IsClosedEmbedding (ProjectiveSpectrum.comap f (relevant f s hs)) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact (ProjectiveSpectrum.comap f (relevant f s hs)).continuous
  · exact comap_injective f s hs
  · intro t ht
    obtain ⟨r, rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus ℬ t).mp ht
    rw [image_zeroLocus f s hs]
    exact ProjectiveSpectrum.isClosed_zeroLocus _ _

theorem localRingHom_surjective (q : ProjectiveSpectrum ℬ) : Function.Surjective
    (HomogeneousLocalization.localRingHom f
      (q.asHomogeneousIdeal.toIdeal.comap f) q.asHomogeneousIdeal.toIdeal rfl) := by
  intro x
  obtain ⟨c, rfl⟩ := x.mk_surjective
  let d : HomogeneousLocalization.NumDenSameDeg 𝒜
      (q.asHomogeneousIdeal.toIdeal.comap f).primeCompl :=
    ⟨c.deg, ⟨s c.num, s.map_mem c.num.property⟩,
      ⟨s c.den, s.map_mem c.den.property⟩, by
        change f (s c.den) ∉ q.asHomogeneousIdeal.toIdeal
        rw [hs]
        exact c.den_mem⟩
  refine ⟨HomogeneousLocalization.mk d, ?_⟩
  apply HomogeneousLocalization.val_injective
  change Localization.mk (f (s c.num)) ⟨f (s c.den), _⟩ =
    Localization.mk (c.num : B) ⟨(c.den : B), _⟩
  simp only [hs]

set_option backward.isDefEq.respectTransparency false in
theorem map_isClosedImmersion : IsClosedImmersion (Proj.map f (relevant f s hs)) where
  isClosedEmbedding := comap_isClosedEmbedding f s hs
  stalkMap_surjective q := by
    change Function.Surjective ((Proj.sheafedSpaceMap f (relevant f s hs)).hom.stalkMap q).hom
    rw [← Proj.localRingHom_comp_stalkIso f (relevant f s hs) (p := q)]
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso (Proj.stalkIso ℬ q).inv).2.comp
      ((localRingHom_surjective f s hs q).comp
        (ConcreteCategory.bijective_of_isIso
          (Proj.stalkIso 𝒜 (ProjectiveSpectrum.comap f (relevant f s hs) q)).hom).2)

end WP.Geometry.SplitGradedProj
