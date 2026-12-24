import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.C0Crossing
import Mathlib.Topology.OpenPartialHomeomorph.Composition

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.ActualCrossing

open WP.V5.Local.ConformalWitness.IntersectionCandidate

/-- A local crossing is preserved by an ACTUAL open embedding, with exact
local trace-set equivalences; no ambient atlas/orientation field is assumed. -/
theorem crossAt_openEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsOpenEmbedding f) (C D : Set X) (p : X)
    (h : CrossAt C D p) : CrossAt (f '' C) (f '' D) (f p) := by
  let : Nonempty X := ⟨p⟩
  obtain ⟨e, hp, he, hlocal⟩ := h
  let F := hf.toOpenPartialHomeomorph f
  let E := F.symm.trans e
  have hleft (x : X) : F.symm (f x) = x := hf.toOpenPartialHomeomorph_left_inv f
  refine ⟨E, ?_, ?_, ?_⟩
  · change f p ∈ F.target ∧ F.symm (f p) ∈ e.source
    refine ⟨?_, ?_⟩
    · simpa only [F, hf.toOpenPartialHomeomorph_target f] using mem_range_self p
    · rw [hleft]
      exact hp
  · change e (F.symm (f p)) = (0, 0)
    rw [hleft]
    exact he
  · intro y hy
    change y ∈ F.target ∧ F.symm y ∈ e.source at hy
    have hyr : y ∈ range f := by
      simpa only [F, hf.toOpenPartialHomeomorph_target f] using hy.1
    have hright : f (F.symm y) = y := hf.toOpenPartialHomeomorph_right_inv f hyr
    have himage (A : Set X) : y ∈ f '' A ↔ F.symm y ∈ A := by
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hh : x = F.symm y := hf.injective (hxy.trans hright.symm)
        exact hh ▸ hx
      · intro hx
        exact ⟨F.symm y, hx, hright⟩
    exact ⟨(himage C).trans (hlocal (F.symm y) hy.2).1,
      (himage D).trans (hlocal (F.symm y) hy.2).2⟩

/-- Pull back a REAL crossing through an ACTUAL open embedding. The source
curve sets are literal preimages, without any asserted Borel selector. -/
theorem crossAt_preimage_openEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsOpenEmbedding f) (C D : Set Y) (p : X)
    (h : CrossAt C D (f p)) : CrossAt (f ⁻¹' C) (f ⁻¹' D) p := by
  let : Nonempty X := ⟨p⟩
  obtain ⟨e, hp, he, hlocal⟩ := h
  let F := hf.toOpenPartialHomeomorph f
  let E := F.trans e
  have happly (x : X) : F x = f x := congrFun (hf.toOpenPartialHomeomorph_apply f) x
  refine ⟨E, ?_, ?_, ?_⟩
  · change p ∈ F.source ∧ F p ∈ e.source
    refine ⟨?_, ?_⟩
    · rw [show F.source = univ from hf.toOpenPartialHomeomorph_source f]
      exact mem_univ p
    · rw [happly]
      exact hp
  · change e (F p) = (0, 0)
    rw [happly]
    exact he
  · intro x hx
    change x ∈ F.source ∧ F x ∈ e.source at hx
    change (f x ∈ C ↔ (e (F x)).2 = 0) ∧ (f x ∈ D ↔ (e (F x)).1 = 0)
    rw [← happly x]
    exact hlocal (F x) hx.2

/-- The ENTIRE one-point intersection is preserved as well; injection is
proved by the same open embedding, rather than assumed on the curve labels. -/
theorem singleCrossing_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsOpenEmbedding f)
    (C D : Set X) (p : X) (hint : C ∩ D = {p}) (hcross : CrossAt C D p) :
    f '' C ∩ f '' D = {f p} ∧ CrossAt (f '' C) (f '' D) (f p) := by
  refine ⟨?_, crossAt_openEmbedding f hf C D p hcross⟩
  rw [← image_inter hf.injective, hint, image_singleton]

end WP.V5.Local.ConformalWitness.ActualCrossing
