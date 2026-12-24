import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteRemote

/-! Discard the orientation and marks, retaining the failed side and the depth test. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

theorem SiteReady.forest {n₀ m : ℕ} {q : PlaneLabelledTree m}
    (h : SiteReady A j N B n₀)
    (hA : 0 < A) (hK : 0 < K) (hk : 1 ≤ k) (hU : 5000000 ≤ U)
    (hh : MeshSmall A K k U j) (hm : m ∈ window N)
    (hq : q ∈ remoteTrees A k j N B g m) :
    let z := -gridLevel A j N g
    let s := siteRadius A j N
    floorLabel (originalPlaneSpatialTree q) (-z - s) ≤ 0 ∧
      ∃ hp : 0 < m, ∃ right : Bool, ∀ i < layerCount j,
        ¬Gate (originalPlaneLabelledTreeContour hp q).contour (2 * m) right z s
          (64 * (K * (siteScale j N * 32 ^ i))) B
          (z + s + U * ↑(K * (siteScale j N * 32 ^ i))) := by
  classical
  cases m with
  | zero => simp [remoteTrees] at hq
  | succ n =>
    rw [remoteTrees] at hq
    obtain ⟨_, y, i, rfl, hf, hg⟩ := Finset.mem_filter.mp hq
    refine ⟨?_, Nat.succ_pos n, h.remote hA hK hk hU hh hm hf hg⟩
    simpa only [neg_neg] using remote_hits hA h.1 hm hf hg h.width

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
