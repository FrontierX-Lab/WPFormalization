import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutGraphGeneration
import Papers.WP.Proof.Geometry.BoundaryOutsidePingPong

/-! At a true lifted wall the plane germ supplies a strict opposite-side
point for the original inward-oriented frame of the other chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicBoundary

private theorem negative_frame_point_in_open_set (P : SL(2,ℝ)) (U : Set ℍ) (hU : IsOpen U)
    {x : ℍ} (hx : x ∈ U) (hAxis : x ∈ range (conjugateAxis P)) :
    ∃ y ∈ U, (P⁻¹ • y).re < 0 := by
  let p := P⁻¹ • x
  have hp : p.re = 0 := (frame_axis_iff P x).mp hAxis
  let w (s : ℝ) : ℍ := ⟨(p : ℂ) - (s : ℂ),by simpa using p.im_pos⟩
  have hW : Continuous w := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun s : ℝ => (p : ℂ) - (s : ℂ))
    exact continuous_const.sub Complex.continuous_ofReal
  have hw₀ : w 0 = p := by apply UpperHalfPlane.ext; simp [w]
  let f (s : ℝ) := P • w s
  have hF : Continuous f := (continuous_const_smul P).comp hW
  have hf₀ : f 0 = x := by change P • w 0 = x; rw [hw₀,smul_inv_smul]
  have hPre : 0 ∈ f ⁻¹' U := by change f 0 ∈ U; rwa [hf₀]
  obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp ((hU.preimage hF).mem_nhds hPre)
  have hδ₂ : δ/2 ∈ ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < δ/2)]
    linarith
  refine ⟨f (δ/2),hSub hδ₂,?_⟩
  change (P⁻¹ • (P • w (δ/2))).re < 0
  rw [inv_smul_smul]
  change ((p : ℂ) - ((δ/2 : ℝ) : ℂ)).re < 0
  rw [Complex.sub_re,Complex.ofReal_re]
  change p.re - δ/2 < 0
  rw [hp]
  linarith

/-- A specified frame containing the whole common wall and facing one
actual incident chamber has a strict negative point in the other. -/
theorem actual_adjacent_chamber_has_opposite_frame_point
    (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ)
    (hs : IsSimpleCut Γ cut) (L : LiftedWall Γ cut) (P : SL(2,ℝ))
    (hAxis : L.val = range (conjugateAxis P))
    {a b : Vertex Γ cut} (hab : a ≠ b)
    (ha : L.val ⊆ frontier (componentRegion Γ cut a))
    (hb : L.val ⊆ frontier (componentRegion Γ cut b))
    (hIn : ∀ x ∈ componentRegion Γ cut b, 0 ≤ (P⁻¹ • x).re) :
    ∃ x ∈ componentRegion Γ cut a, (P⁻¹ • x).re < 0 := by
  obtain ⟨c,d,hcd,_,_,hc,hd,hGerms⟩ := wall_two_chambers Γ cut hs L
  obtain ⟨x,hx⟩ : L.val.Nonempty := ⟨conjugateAxis P 0,hAxis.symm ▸ mem_range_self 0⟩
  obtain ⟨U,hU,hxU,hCover⟩ := hGerms x hx
  obtain ⟨y,hy,hNeg⟩ := negative_frame_point_in_open_set P U hU hxU (hAxis ▸ hx)
  have hSide : y ∈ componentRegion Γ cut a ∪ componentRegion Γ cut b := by
    have hCases := hCover hy
    rcases hCases with (hL | hc') | hd'
    · exact False.elim (hNeg.ne ((frame_axis_iff P y).mp (hAxis ▸ hL)))
    · rcases same_wall_neighbor_pairs Γ cut hs L hcd hab hc hd ha hb with h | h
      · exact Or.inl (h.1 ▸ hc')
      · exact Or.inr (h.1 ▸ hc')
    · rcases same_wall_neighbor_pairs Γ cut hs L hcd hab hc hd ha hb with h | h
      · exact Or.inr (h.2 ▸ hd')
      · exact Or.inl (h.2 ▸ hd')
  exact ⟨y,hSide.resolve_right (fun hb' => hNeg.not_ge (hIn y hb')),hNeg⟩

#print axioms actual_adjacent_chamber_has_opposite_frame_point

end WP.V5.Local.CutTree
