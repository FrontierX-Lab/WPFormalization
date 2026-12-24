import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwapBuild

/-! Alignments preserving both endpoints recover the ordered labelled tree
whenever the receiving root has a single contour corner. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open FiniteLabelledContour

private theorem dart_at_point {U : Type} {n : ℕ} (a : FiniteLabelledContour U n) :
    ∃ d, a.dartVertex d = none := by
  obtain ⟨v, hv⟩ := a.contour.minimum_attained
  obtain ⟨i, rfl⟩ := a.visits v
  have hi := (a.target_eq_none_iff i).mpr hv
  exact ⟨(i,true), by simp [dartVertex, edgeTarget, hi]⟩

variable {m : ℕ} (hm : 0 < m) (q t : PlaneLabelledTree m)

local notation "a" => originalPlaneLabelledTreeContour hm q
local notation "A" => originalPlaneLabelledTreePairing hm q
local notation "b" => originalPlaneLabelledTreeContour hm t
local notation "B" => originalPlaneLabelledTreePairing hm t

theorem eq_of_alignment {e φ} (h : Alignment (a) (A) (b) (B) e φ)
    (hs : Solo (b)) (h₁ : φ (origin (a)) = origin (b)) (h₂ : φ none = none) :
    q = t := by
  let s : SignedPlaneTree m := (q, false)
  let u : SignedPlaneTree m := (t, false)
  have he := h.firstDart_eq hs h₁ h₂
  let g : RootedQuadRotation.Iso (s.rotation hm) (u.rotation hm) :=
    successorRotationIso (a) (A) s.duration (s.vertices hm) (firstDart (a))
      (b) (B) u.duration (u.vertices hm) (firstDart (b)) e h.1 h.2.1 he
  suffices s = u from congrArg Prod.fst this
  apply SignedPlaneTree.eq_of_pointed_iso hm s u g
  obtain ⟨d, hd⟩ := dart_at_point (a)
  have hv : u.vertexEquiv hm
      (g.vertexMap ((s.vertexEquiv hm).symm ((a).dartVertex d))) = (b).dartVertex (e d) :=
    successorRotationIso_vertex (a) (A) s.duration (s.vertices hm) (firstDart (a))
      (b) (B) u.duration (u.vertices hm) (firstDart (b)) e h.1 h.2.1 he d
  rw [← h.2.2.1, hd, h₂] at hv
  apply (u.vertexEquiv hm).injective
  unfold SignedPlaneTree.distinguished
  rw [Equiv.apply_symm_apply]
  exact hv

def Swaps : Prop :=
  ∃ e φ, Alignment (a) (A) (b) (B) e φ ∧ φ (origin (a)) = none ∧ φ none = origin (b)

theorem exists_swap : ∃ q, Swaps hm q t :=
  exists_swapped_contour (b) (B) (originalPlaneSpatialContour_duration t)
    (originalPlaneLabelledTree_vertex_card hm t) hm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
