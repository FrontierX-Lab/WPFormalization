import Papers.WP.Proof.Topology.PlanarSquareAnnulus

noncomputable section
open Set Schoenflies

namespace WP.Topology.PlanarArcParameters

/-- Concrete data for an already proved arc, with its endpoints retained. -/
structure ArcParameter (A : Set Plane) (p q : Plane) where
  map : ℝ → Plane
  continuousOn : ContinuousOn map unitInterval
  injOn : InjOn map unitInterval
  image_eq : map '' unitInterval = A
  at_zero : map 0 = p
  at_one : map 1 = q

namespace ArcParameter

def chosen {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) : ArcParameter A p q :=
  Classical.choice (by
    obtain ⟨f,hf,hi,him,h0,h1⟩ := h
    exact ⟨⟨f,hf,hi,him,h0,h1⟩⟩)

lemma mapsTo {A : Set Plane} {p q : Plane} (a : ArcParameter A p q) :
    MapsTo a.map unitInterval A := by
  intro t ht
  simpa only [a.image_eq] using mem_image_of_mem a.map ht

def concat {A B : Set Plane} {p q r : Plane} (a : ArcParameter A p q) (b : ArcParameter B q r)
    (hmeet : ∀ z ∈ A, z ∈ B → z = q) : ArcParameter (A ∪ B) p r where
  map := concatenate a.map b.map
  continuousOn := continuousOn_concatenate a.continuousOn b.continuousOn
    (a.at_one.trans b.at_zero.symm)
  injOn := injOn_concatenate a.injOn b.injOn (a.at_one.trans b.at_zero.symm) (by
    intro z hza hzb
    rw [a.image_eq] at hza
    rw [b.image_eq] at hzb
    rw [a.at_one]
    exact hmeet z hza hzb)
  image_eq := by rw [image_concatenate (a.at_one.trans b.at_zero.symm),a.image_eq,b.image_eq]
  at_zero := by rw [concatenate_zero,a.at_zero]
  at_one := by rw [concatenate_one,b.at_one]

lemma concat_left {A B : Set Plane} {p q r : Plane} (a : ArcParameter A p q) (b : ArcParameter B q r)
    (hmeet : ∀ z ∈ A, z ∈ B → z = q) {t : ℝ} (ht : t ∈ unitInterval) :
    (a.concat b hmeet).map (t / 2) = a.map t := by
  change concatenate a.map b.map (t / 2) = _
  rw [concatenate_of_le (by linarith [ht.2])]
  congr 1
  ring

lemma concat_right {A B : Set Plane} {p q r : Plane} (a : ArcParameter A p q) (b : ArcParameter B q r)
    (hmeet : ∀ z ∈ A, z ∈ B → z = q) {t : ℝ} (ht : t ∈ unitInterval) :
    (a.concat b hmeet).map ((t + 1) / 2) = b.map t := by
  change concatenate a.map b.map ((t + 1) / 2) = _
  rw [concatenate_upperHalf (a.at_one.trans b.at_zero.symm)
    ⟨by linarith [ht.1],by linarith [ht.2]⟩]
  congr 1
  ring

lemma loop_isLoop {A B : Set Plane} {p q : Plane} (a : ArcParameter A p q)
    (b : ArcParameter B q p) (hmeet : ∀ z ∈ A, z ∈ B → z = p ∨ z = q) :
    IsLoop (concatenate a.map b.map) :=
  IsLoop.concatenate a.continuousOn a.injOn b.continuousOn b.injOn
    (a.at_one.trans b.at_zero.symm) (b.at_one.trans a.at_zero.symm) (by
      intro z hza hzb
      rw [a.image_eq] at hza
      rw [b.image_eq] at hzb
      rw [a.at_zero,a.at_one]
      exact hmeet z hza hzb)

lemma loop_image {A B : Set Plane} {p q : Plane} (a : ArcParameter A p q) (b : ArcParameter B q p) :
    concatenate a.map b.map '' unitInterval = A ∪ B := by
  rw [image_concatenate (a.at_one.trans b.at_zero.symm),a.image_eq,b.image_eq]

lemma loop_left {A B : Set Plane} {p q : Plane} (a : ArcParameter A p q) (b : ArcParameter B q p)
    {t : ℝ} (ht : t ∈ unitInterval) : concatenate a.map b.map (t / 2) = a.map t := by
  rw [concatenate_of_le (by linarith [ht.2])]
  congr 1
  ring

lemma loop_right {A B : Set Plane} {p q : Plane} (a : ArcParameter A p q) (b : ArcParameter B q p)
    {t : ℝ} (ht : t ∈ unitInterval) : concatenate a.map b.map ((t + 1) / 2) = b.map t := by
  rw [concatenate_upperHalf (a.at_one.trans b.at_zero.symm)
    ⟨by linarith [ht.1],by linarith [ht.2]⟩]
  congr 1
  ring

end ArcParameter

/-- Realize a parameter-matching homeomorphism of two Jordan loops by an
ambient plane homeomorphism. This is a direct invocation of the checked
Jordan extension, with every parameter value preserved. -/
theorem exists_plane_homeomorph_of_loops {f g : ℝ → Plane} (hf : IsLoop f) (hg : IsLoop g) :
    ∃ F : Plane ≃ₜ Plane, (∀ t ∈ unitInterval, F (f t) = g t) ∧
      F '' (f '' unitInterval) = g '' unitInterval := by
  obtain ⟨e,he⟩ := hf.exists_homeomorph hg
  obtain ⟨F,hF⟩ := jordan_schoenflies_of_homeomorph
    (show IsJordanCurve (f '' unitInterval) from ⟨f,hf,rfl⟩)
    (show IsJordanCurve (g '' unitInterval) from ⟨g,hg,rfl⟩) e
  have hparam : ∀ t ∈ unitInterval, F (f t) = g t := by
    intro t ht
    exact (hF ⟨f t,mem_image_of_mem f ht⟩).trans (he t ht)
  refine ⟨F,hparam,?_⟩
  ext y
  constructor
  · rintro ⟨x,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,(hparam t ht).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨f t,mem_image_of_mem f ht,hparam t ht⟩

end WP.Topology.PlanarArcParameters
