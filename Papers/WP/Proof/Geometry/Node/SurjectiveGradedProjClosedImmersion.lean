import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Surjective graded homomorphisms induce actual closed immersions of Proj.
Homogeneous lifts are obtained by decomposing any preimage, without a ring section. -/
noncomputable section
namespace WP.Geometry.SurjectiveGradedProj
open AlgebraicGeometry CategoryTheory Topology HomogeneousIdeal HomogeneousLocalization

universe u
variable {A B σ τ : Type u} [CommRing A] [CommRing B]
variable [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
variable {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
variable (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)

include hf

/-- Every homogeneous target element has a preimage of the same degree. -/
theorem exists_homogeneous_preimage (n : ℕ) (b : ℬ n) :
    ∃ a : 𝒜 n, f a = b := by
  obtain ⟨a, ha⟩ := hf b
  refine ⟨DirectSum.decompose 𝒜 a n, ?_⟩
  rw [f.map_directSumDecompose, ha, DirectSum.decompose_of_mem_same ℬ b.property]

def homogeneousLift (n : ℕ) (b : ℬ n) : 𝒜 n :=
  Classical.choose (exists_homogeneous_preimage f hf n b)

@[simp] theorem homogeneousLift_map (n : ℕ) (b : ℬ n) :
    f (homogeneousLift f hf n b) = b :=
  Classical.choose_spec (exists_homogeneous_preimage f hf n b)

theorem relevant : irrelevant ℬ ≤ (irrelevant 𝒜).map f := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn b hb
  obtain ⟨a, ha⟩ := exists_homogeneous_preimage f hf n ⟨b, hb⟩
  change f a = b at ha
  rw [← ha]
  exact Ideal.mem_map_of_mem f
    (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn a.property)

private theorem comap_map (p : ProjectiveSpectrum 𝒜)
    (hk : RingHom.ker f.toRingHom ≤ p.asHomogeneousIdeal.toIdeal) :
    (p.asHomogeneousIdeal.map f).comap f = p.asHomogeneousIdeal := by
  apply HomogeneousIdeal.ext
  change Ideal.comap f (Ideal.map f p.asHomogeneousIdeal.toIdeal) = _
  rw [Ideal.comap_map_of_surjective f (hf)]
  exact sup_of_le_left hk

def liftPoint (p : ProjectiveSpectrum 𝒜)
    (hk : RingHom.ker f.toRingHom ≤ p.asHomogeneousIdeal.toIdeal) : ProjectiveSpectrum ℬ where
  asHomogeneousIdeal := p.asHomogeneousIdeal.map f
  isPrime := Ideal.map_isPrime_of_surjective (hf) hk
  not_irrelevant_le h := by
    apply p.not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le]
    intro n hn a ha
    have hm : f a ∈ p.asHomogeneousIdeal.map f :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem ℬ hn (f.map_mem ha))
    have hc := comap_map f hf p hk
    change a ∈ (p.asHomogeneousIdeal.map f).comap f at hm
    rwa [hc] at hm

@[simp] theorem comap_liftPoint (p : ProjectiveSpectrum 𝒜)
    (hk : RingHom.ker f.toRingHom ≤ p.asHomogeneousIdeal.toIdeal) :
    ProjectiveSpectrum.comap f (relevant f hf) (liftPoint f hf p hk) = p := by
  apply ProjectiveSpectrum.ext
  exact comap_map f hf p hk

theorem comap_injective : Function.Injective (ProjectiveSpectrum.comap f (relevant f hf)) := by
  intro p q hpq
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  apply Ideal.comap_injective_of_surjective f (hf)
  exact congrArg (fun p : ProjectiveSpectrum 𝒜 => p.asHomogeneousIdeal.toIdeal) hpq

theorem range_comap : Set.range (ProjectiveSpectrum.comap f (relevant f hf)) =
    ProjectiveSpectrum.zeroLocus 𝒜 (RingHom.ker f.toRingHom) := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩ a ha
    change f a ∈ q.asHomogeneousIdeal
    change f a = 0 at ha
    rw [ha]
    exact q.asHomogeneousIdeal.zero_mem
  · intro hp
    exact ⟨liftPoint f hf p hp, comap_liftPoint f hf p hp⟩

theorem image_zeroLocus (t : Set B) :
    ProjectiveSpectrum.comap f (relevant f hf) '' ProjectiveSpectrum.zeroLocus ℬ t =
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
    refine ⟨liftPoint f hf p hk, ?_, comap_liftPoint f hf p hk⟩
    intro b hb
    obtain ⟨a, rfl⟩ := hf b
    have ha : a ∈ p.asHomogeneousIdeal := hp (Or.inl hb)
    change f a ∈ Ideal.map f p.asHomogeneousIdeal.toIdeal
    exact Ideal.mem_map_of_mem f ha

theorem comap_isClosedEmbedding :
    IsClosedEmbedding (ProjectiveSpectrum.comap f (relevant f hf)) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact (ProjectiveSpectrum.comap f (relevant f hf)).continuous
  · exact comap_injective f hf
  · intro t ht
    obtain ⟨r, rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus ℬ t).mp ht
    rw [image_zeroLocus f hf]
    exact ProjectiveSpectrum.isClosed_zeroLocus _ _

theorem localRingHom_surjective (q : ProjectiveSpectrum ℬ) : Function.Surjective
    (HomogeneousLocalization.localRingHom f
      (q.asHomogeneousIdeal.toIdeal.comap f) q.asHomogeneousIdeal.toIdeal rfl) := by
  intro x
  obtain ⟨c, rfl⟩ := x.mk_surjective
  let a := homogeneousLift f hf c.deg c.num
  let b := homogeneousLift f hf c.deg c.den
  let d : HomogeneousLocalization.NumDenSameDeg 𝒜
      (q.asHomogeneousIdeal.toIdeal.comap f).primeCompl :=
    ⟨c.deg, a, b, by
      change f b ∉ q.asHomogeneousIdeal.toIdeal
      rw [homogeneousLift_map]
      exact c.den_mem⟩
  refine ⟨HomogeneousLocalization.mk d, ?_⟩
  apply HomogeneousLocalization.val_injective
  change Localization.mk (f a) ⟨f b, _⟩ =
    Localization.mk (c.num : B) ⟨(c.den : B), _⟩
  simp only [a, b, homogeneousLift_map]

set_option backward.isDefEq.respectTransparency false in
theorem map_isClosedImmersion : IsClosedImmersion (Proj.map f (relevant f hf)) where
  isClosedEmbedding := comap_isClosedEmbedding f hf
  stalkMap_surjective q := by
    change Function.Surjective ((Proj.sheafedSpaceMap f (relevant f hf)).hom.stalkMap q).hom
    rw [← Proj.localRingHom_comp_stalkIso f (relevant f hf) (p := q)]
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso (Proj.stalkIso ℬ q).inv).2.comp
      ((localRingHom_surjective f hf q).comp
        (ConcreteCategory.bijective_of_isIso
          (Proj.stalkIso 𝒜 (ProjectiveSpectrum.comap f (relevant f hf) q)).hom).2)

end WP.Geometry.SurjectiveGradedProj
