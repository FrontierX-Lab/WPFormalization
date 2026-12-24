import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwapAlignment

/-! Read the same actual rotation from a descending dart at the former
distinguished vertex. No displacement of the two graph endpoints is needed. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)
    (hN : n = 2 * m) (hV : Nat.card V = m + 1) (hm : 0 < m)

local notation "R₀" => origin c
local notation "d" => c.incomingAtPoint (R₀)
local notation "hd" => c.incomingAtPoint_endpoint (R₀)

include hN hV in
theorem exists_swapped_contour :
    ∃ q : PlaneLabelledTree m, ∃ e φ,
      Alignment (originalPlaneLabelledTreeContour hm q) (originalPlaneLabelledTreePairing hm q)
        c p e φ ∧ φ (origin (originalPlaneLabelledTreeContour hm q)) = none ∧
        φ none = origin c := by
  obtain ⟨s, hs⟩ := exists_initial_dart c (r := R₀) (by simp [origin])
  let q := c.repointedPlaneLabelledTree p (R₀) m hN hV (d) (hd) s
  let a := originalPlaneLabelledTreeContour hm q
  let e := c.repointedMarkedTree_dartEquiv (R₀) p m hN hV (d) (hd) s
  have hr := c.repointedMarkedTree_dartEquiv_rotate p (R₀) m hN hV (d) (hd) hm s
  have hf := c.repointedMarkedTree_dartEquiv_flip (R₀) p m hN hV (d) (hd) s
  obtain ⟨φ, hφ⟩ := exists_alignment (originalPlaneSpatialContour_duration q)
    (originalPlaneLabelledTree_vertex_card hm q) hN hV e hr hf
  refine ⟨q, e, φ, hφ, ?_, ?_⟩
  · let i := (⟨0, a.size_pos⟩ : Fin _)
    have he : origin a = a.dartVertex (i, false) := by
      change some (a.contour.corner i.val) = some (a.vertex i)
      rw [a.contour_corner_fin]
    change φ (origin a) = none
    rw [he, hφ.2.2.1]
    change c.dartVertex (c.repointedMarkedTree_downAt (R₀) p m hN hV (d) (hd) s i).val = none
    rw [show c.repointedMarkedTree_downAt (R₀) p m hN hV (d) (hd) s i = s from
      c.repointedMarkedTree_downAt_zero p (R₀) m hN hV (d) (hd) hm s]
    exact hs
  · let Z := c.repointedMarkedTree_readout p (R₀) m hN hV (d) (hd) hm s
    let i := Z.J.symm (d)
    have ht : a.target i = none := (Z.point i).mpr (by
      rw [show Z.J i = d from Z.J.apply_symm_apply _]
      exact hd)
    have hnew : a.dartVertex (i, true) = none := by
      change (a.target i).map _ = none
      rw [ht]
      rfl
    rw [← hnew, hφ.2.2.1]
    exact (Z.point i).mp ht

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
