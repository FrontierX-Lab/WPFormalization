import Papers.WP.Proof.Tight.JointCuspSecant
import Papers.WP.Proof.Local.CutTree.ComponentConvexity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalGeodesicInteriorOrFrontier

/-! The endpoints of a geodesic arc through a cut chamber are determined
by its ambient lifted line. This also handles meetings at an endpoint. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut.CuspRun
open Set Function
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.GeodesicNeighborhood (klein_image_isometric_interval)

variable {Γ : SurfaceGroup} {m : ℕ} {a : Fin m → PSLAxis Γ} (c : Vertex Γ a)
  (f : ℝ → ℍ)
local notation "C" => componentRegion Γ a c

def Through (s t : ℝ) : Prop :=
  s < t ∧ f s ∉ (C) ∧ f t ∉ (C) ∧ ∀ r ∈ Ioo s t, f r ∈ (C)

theorem between (hf : Isometry f) (s u t : ℝ)
    (hs : f s ∈ (C)) (ht : f t ∈ (C)) (hsu : s ≤ u) (hut : u ≤ t) :
    f u ∈ (C) := by
  have h : u ∈ uIcc s t := by rw [uIcc_of_le (hsu.trans hut)]; exact ⟨hsu, hut⟩
  have h' : klein (f u) ∈ segment ℝ (klein (f s)) (klein (f t)) :=
    (klein_image_isometric_interval f hf s t) ▸ mem_image_of_mem _ (mem_image_of_mem _ h)
  have he := (componentRegion_klein_convex Γ a c).segment_subset
    (mem_image_of_mem _ hs) (mem_image_of_mem _ ht) h'
  exact (klein_injective.mem_set_image).mp he

lemma exact_arc (hf : Isometry f) (s t : ℝ) (h : Through c f s t) :
    (C) ∩ range f = f '' Ioo s t := by
  obtain ⟨u, hu⟩ := exists_between h.1
  have hU := h.2.2.2 u hu
  ext z
  constructor
  · rintro ⟨hz, r, rfl⟩
    refine ⟨r, ⟨lt_of_not_ge ?_, lt_of_not_ge ?_⟩, rfl⟩
    · exact fun hr => h.2.1 (between c f hf r s u hz hU hr hu.1.le)
    exact fun hr => h.2.2.1 (between c f hf u t r hU hz hu.2.le hr)
  rintro ⟨r, hr, rfl⟩
  exact ⟨h.2.2.2 r hr, mem_range_self _⟩

theorem endpoints (hf : Isometry f) (s t : ℝ) (h : Through c f s t) :
    closure ((C) ∩ range f) \ (C) = {f s, f t} := by
  rw [exact_arc c f hf s t h]
  have he : closure (f '' Ioo s t) = f '' Icc s t := by
    refine le_antisymm ((isCompact_Icc.image hf.continuous).isClosed.closure_subset_iff.mpr
      (image_mono Ioo_subset_Icc_self)) ?_
    rw [← closure_Ioo h.1.ne]
    exact image_closure_subset_closure_image hf.continuous
  rw [he]
  ext z
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hn⟩
    rcases hr.1.eq_or_lt with h₀ | h₀
    · exact Or.inl (congrArg f h₀.symm)
    rcases hr.2.eq_or_lt with h₁ | h₁
    · exact Or.inr (congrArg f h₁)
    exact (hn (h.2.2.2 r ⟨h₀, h₁⟩)).elim
  rintro (rfl | hz)
  · exact ⟨mem_image_of_mem _ (left_mem_Icc.mpr h.1.le), h.2.1⟩
  rw [show z = f t from hz]
  exact ⟨mem_image_of_mem _ (right_mem_Icc.mpr h.1.le), h.2.2.1⟩

end WP.V5.GenuineChildCut.CuspRun
end
