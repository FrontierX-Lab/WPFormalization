import Papers.WP.Proof.Geometry.ActualCuspCutoff.HyperbolicSegment
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Connected.PathConnected

/-! Compact representatives of the matched cuff germs give one common
covering radius, including for every deck translate of a sewn piece. -/

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.DisjointCarriers

private theorem hyperbolicBall_preconnected (x : ℍ) (r : ℝ) (hr : 0 < r) :
    IsPreconnected (ball x r) := by
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  refine ⟨x,mem_ball_self hr,?_⟩
  intro y hy
  obtain ⟨γ,h₀,h₁,hSmooth,hDist,_⟩ := WP.V5.Spectral.PlanarCutoffs.smooth_original_hyperbolic_segment x y
  have hγ : Continuous γ := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hSmooth.continuous
  let p : Path x y := ⟨⟨γ ∘ Subtype.val,hγ.comp continuous_subtype_val⟩,h₀,h₁⟩
  refine ⟨p,fun s => ?_⟩
  change dist (γ (s:ℝ)) x < r
  rw [dist_comm,← h₀,hDist,abs_of_nonneg s.property.1]
  have hy' : dist x y < r := by simpa only [dist_comm] using mem_ball.mp hy
  exact (mul_le_of_le_one_left dist_nonneg s.property.2).trans_lt hy'

private theorem ball_subset_of_frontier_avoided {X : Type*} [MetricSpace X]
    (C : Set X) (x : X) (hx : x ∈ C) (r : ℝ) (hr : 0 < r)
    (hPre : IsPreconnected (ball x r)) (hAvoid : Disjoint (ball x r) (frontier C)) :
    ball x r ⊆ C := by
  have hCover : ball x r ⊆ interior C ∪ interior Cᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun _ hz hzF => Set.disjoint_left.mp hAvoid hz hzF
  have hDisj : ball x r ∩ (interior C ∩ interior Cᶜ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun _ hz => (interior_subset hz.2.2) (interior_subset hz.2.1)
  have hCase := (isPreconnected_iff_subset_of_disjoint.mp hPre) (interior C) (interior Cᶜ)
    isOpen_interior isOpen_interior hCover hDisj
  exact (hCase.resolve_right fun hf => (interior_subset (hf (mem_ball_self hr))) hx).trans interior_subset

/-- The translates of the original closed cores fill H² once the physical
boundary has compact representatives with actual open sewn neighborhoods.
The ambient action need not be known discrete to prove this covering. -/
theorem hyperbolic_cover_of_compact_seams {G ι : Type*} [Group G] [MulAction G ℍ]
    (C : ι → Set ℍ) (K : Set ℍ) (hK : IsCompact K)
    (U : Set ℍ) (hUnion : U = ⋃ i, C i) (hNonempty : U.Nonempty)
    (hSeams : K ⊆ interior U)
    (hIso : ∀ g : G, Isometry (fun z : ℍ => g • z))
    (hInv : ∀ g : G, ∀ z ∈ U, g • z ∈ U)
    (hRep : ∀ i, ∀ z ∈ frontier (C i), ∃ g : G, ∃ w ∈ K, g • w = z) :
    U = univ := by
  obtain ⟨δ,hδ,hThick⟩ := hK.exists_thickening_subset_open isOpen_interior hSeams
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  have hFront : ∀ i, ∀ z ∈ frontier (C i), ball z δ ⊆ U := by
    intro i z hz x hx
    obtain ⟨g,w,hw,rfl⟩ := hRep i z hz
    obtain ⟨y,rfl⟩ := MulAction.surjective g x
    have hNear : y ∈ ball w δ := by
      apply mem_ball.mpr
      rw [← (hIso g).dist_eq y w]
      exact hx
    exact hInv g y (interior_subset (hThick (ball_subset_thickening hw δ hNear)))
  have hBall (x : ℍ) (hx : x ∈ U) : ball x r ⊆ U := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hUnion ▸ hx)
    by_cases hMeet : ∃ z ∈ frontier (C i), z ∈ ball x r
    · obtain ⟨z,hz,hzx⟩ := hMeet
      intro y hyx
      apply hFront i z hz
      exact mem_ball.mpr (by
        have ht := dist_triangle y x z
        have hy := mem_ball.mp hyx
        have hz' : dist x z < r := by simpa only [dist_comm] using mem_ball.mp hzx
        dsimp only [r] at hy hz'
        linarith)
    · have hAvoid : Disjoint (ball x r) (frontier (C i)) :=
        Set.disjoint_left.mpr fun z hz hF => hMeet ⟨z,hF,hz⟩
      have hSub := ball_subset_of_frontier_avoided (C i) x hi r hr
        (hyperbolicBall_preconnected x r hr) hAvoid
      exact hSub.trans (hUnion.symm ▸ subset_iUnion C i)
  have hOpen : IsOpen U := Metric.isOpen_iff.mpr fun x hx => ⟨r,hr,hBall x hx⟩
  have hClosed : IsClosed U := by
    rw [← closure_eq_iff_isClosed]
    apply subset_antisymm _ subset_closure
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx r hr
    exact hBall y hy hxy
  exact IsClopen.eq_univ ⟨hClosed,hOpen⟩ hNonempty

end WP.V5.Stage1.DisjointCarriers
