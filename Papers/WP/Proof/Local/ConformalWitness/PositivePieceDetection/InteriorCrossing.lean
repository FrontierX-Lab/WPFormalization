import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.CrossingTransport

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.PositivePieceDetection

open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.ActualCrossing

/-- A true embedding transports a crossing whose ENTIRE curves stay in the
actual ambient interior of its image. All open restrictions are constructed. -/
theorem crossAt_embedding_interior {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsEmbedding f) (C D : Set X) (p : X)
    (hC : f '' C ⊆ interior (range f)) (hD : f '' D ⊆ interior (range f))
    (hc : CrossAt C D p) : CrossAt (f '' C) (f '' D) (f p) := by
  let U : Set X := f ⁻¹' interior (range f)
  have hU : IsOpen U := isOpen_interior.preimage hf.continuous
  let j : U → Y := fun x => f x.val
  have hj : IsEmbedding j := hf.comp IsEmbedding.subtypeVal
  have hr : range j = interior (range f) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hy
      obtain ⟨x, rfl⟩ := interior_subset hy
      exact ⟨⟨x, hy⟩, rfl⟩
  have hjo : IsOpenEmbedding j := ⟨hj, hr ▸ isOpen_interior⟩
  have hpC : p ∈ C := by
    obtain ⟨e, hp, he, hlocal⟩ := hc
    exact (hlocal p hp).1.mpr (by rw [he])
  let pU : U := ⟨p, hC ⟨p, hpC, rfl⟩⟩
  have hpre := crossAt_preimage_openEmbedding (Subtype.val : U → X)
    hU.isOpenEmbedding_subtypeVal C D pU hc
  have himage (A : Set X) (hA : f '' A ⊆ interior (range f)) :
      j '' ((Subtype.val : U → X) ⁻¹' A) = f '' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hA ⟨x, hx, rfl⟩⟩, hx, rfl⟩
  have hfinal := crossAt_openEmbedding j hjo _ _ pU hpre
  rw [himage C hC, himage D hD] at hfinal
  exact hfinal

/-- Complete singleton intersection is retained by that SAME point map. -/
theorem singleCrossing_embedding_interior {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsEmbedding f) (C D : Set X) (p : X)
    (hC : f '' C ⊆ interior (range f)) (hD : f '' D ⊆ interior (range f))
    (hi : C ∩ D = {p}) (hc : CrossAt C D p) :
    f '' C ∩ f '' D = {f p} ∧ CrossAt (f '' C) (f '' D) (f p) := by
  refine ⟨?_, crossAt_embedding_interior f hf C D p hC hD hc⟩
  rw [← image_inter hf.injective, hi, image_singleton]

end WP.V5.Local.ConformalWitness.PositivePieceDetection
