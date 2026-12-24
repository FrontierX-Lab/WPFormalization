import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinDualEdge
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedActiveSites

/-! The finite part of the original red frontier projects onto precisely
the original cubic edges and the half-infinite folded leaf edges. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The full lift of the finite part of the dual tree in the original atlas. -/
def finiteOriginPhysicalDualSpine (t : StrictFiniteTree 0) (R : FiniteRealization t.val) : Set ℍ :=
  {z | ∃ (v w : Vertex (.inl t.val)) (j k : Fin 3) (d : R.cusps.lift.group),
    AdjacentSides (.inl t.val) v j w k ∧
      klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (v,d)) (finiteOriginKleinDualCenter t R (w,d))}

/-- A point ties two genuinely distinct original sites at the all-deck
maximum exactly when it lies on the finite dual tree in the same atlas. -/
theorem actual_finite_origin_distinct_nearest_sites_iff_dual_spine (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) (z : ℍ) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    z ∈ finiteOriginPhysicalDualSpine t R ↔
      ∃ a b : Δ, originKleinPole (M a) ≠ originKleinPole (M b) ∧
        (M a • z).im = (M b • z).im ∧ ∀ e : Δ, (M e • z).im ≤ (M a • z).im := by
  intro Δ i C M
  constructor
  · rintro ⟨v,w,j,k,d,hSide,hz⟩
    obtain ⟨a,b,ha,hb,hNe⟩ := actual_finite_ordinary_seam_origin_sites t R hN v w j k hSide d
    exact ⟨a,b,hNe,(actual_finite_ordinary_seam_dual_eq_voronoi t R hN v w j k hSide d z
      a b ha hb).mp hz⟩
  · rintro ⟨a,b,hNe,hTie,hAll⟩
    let h := 1/(M a • z).im
    let X := originKleinSupportPlane z h
    have hh : 0 < h := one_div_pos.mpr (UpperHalfPlane.im_pos _)
    have hDom (e : Δ) : originKleinDecoration (M e) ≤ X (originKleinPole (M e)) :=
      (originKleinDecoration_le_support_iff (M e) z hh).mpr
        (one_div_le_one_div_of_le (UpperHalfPlane.im_pos _) (hAll e))
    have ha : X (originKleinPole (M a)) = originKleinDecoration (M a) :=
      (originKleinSupportPlane_eq_decoration_iff (M a) z hh).mpr rfl
    have hb : X (originKleinPole (M b)) = originKleinDecoration (M b) :=
      (originKleinSupportPlane_eq_decoration_iff (M b) z hh).mpr (congrArg (1/·) hTie.symm)
    rcases actual_origin_two_site_support_cubic_or_ordinary_side t R hN z h hh a b hNe hDom ha hb with
      ⟨⟨v,d⟩,ab,y,hV,hyR,hyI,hz⟩ | ⟨⟨v,d⟩,j,hMatch,hSide⟩
    · have he := (actual_finite_atlas_plane_eq_dual_support t R (v,d)).2.2
      simp only [hV] at he
      obtain ⟨y',hy'R,hy'I,hy'⟩ := he
      have hY : y' = y := UpperHalfPlane.ext (Complex.ext (hy'R.trans hyR.symm) (hy'I.trans hyI.symm))
      have hCenter : finiteOriginKleinDualCenter t R (v,d) = klein z := by
        rw [hy',hY,hz]
      rcases actual_finiteAtlas_side_incidence t.val v 0 with ⟨w,k,hw⟩ | ⟨w,k,hw⟩ | ⟨hv,_⟩
      · exact ⟨v,w,0,k,d,hw,hCenter ▸ left_mem_segment ℝ _ _⟩
      · exact ⟨w,v,k,0,d,hw,hCenter ▸ right_mem_segment ℝ _ _⟩
      · have hNone : vertexAngles (.inl t.val) v = none := hv
        rw [hV] at hNone
        cases hNone
    · let G := finiteOriginKleinTileCorner t R (v,d)
      have hUp (v' w' : Vertex (.inl t.val)) (j' k' : Fin 3)
          (hS : AdjacentSides (.inl t.val) v' j' w' k')
          (hM : (originKleinPole (M a) = finiteOriginKleinTileCorner t R (v',d) j' ∧
              originKleinPole (M b) = finiteOriginKleinTileCorner t R (v',d) (j'+1)) ∨
            (originKleinPole (M b) = finiteOriginKleinTileCorner t R (v',d) j' ∧
              originKleinPole (M a) = finiteOriginKleinTileCorner t R (v',d) (j'+1))) :
          z ∈ finiteOriginPhysicalDualSpine t R := by
        refine ⟨v',w',j',k',d,hS,?_⟩
        have hDual := actual_finite_ordinary_seam_dual_eq_voronoi t R hN v' w' j' k' hS d z
        rcases hM with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
        · exact (hDual a b h₀ h₁).mpr ⟨hTie,hAll⟩
        · exact (hDual b a h₀ h₁).mpr ⟨hTie.symm,fun e => (hAll e).trans_eq hTie⟩
      rcases hSide with ⟨w,k,hw⟩ | ⟨w,k,hw⟩
      · exact hUp v w j k hw (hMatch.imp id (fun h => ⟨h.2,h.1⟩))
      · let H := finiteOriginKleinTileCorner t R (w,d)
        have hAdj := actual_finite_klein_seam_corners R.geometry.atlas w v k j hw
          (finiteOriginKleinChart t R w) (finiteOriginKleinChart t R v) (d:SL(2,ℝ))
          (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)
        have hG₀ : H k = G (j+1) := hAdj.1
        have hG₁ : H (k+1) = G j := hAdj.2.1
        apply hUp w v k j hw
        change (_ = H k ∧ _ = H (k+1)) ∨ (_ = H k ∧ _ = H (k+1))
        rw [hG₀,hG₁]
        exact hMatch.symm.imp id And.symm

/-- The literal width-one red frontier and the original dual tree have
the same projected points on the very same finite cusped surface. -/
theorem actual_finite_root_red_projection_eq_dual_spine (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
    (fun q : ℍ => π (P • q)) '' frontier (originHeightCell Δ P) =
      π '' finiteOriginPhysicalDualSpine t R := by
  intro Δ P π
  ext x
  constructor
  · rintro ⟨q,hRed,rfl⟩
    obtain ⟨a,b,hNe,ha,hb,hMax⟩ := actual_root_red_point_has_distinct_maximal_sites t R q hRed
    exact ⟨P • q,(actual_finite_origin_distinct_nearest_sites_iff_dual_spine t R hN (P • q)).mpr
      ⟨a,b,hNe,ha.trans hb.symm,fun e => (hMax e).trans_eq ha.symm⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,b,hNe,hTie,hMax⟩ :=
      (actual_finite_origin_distinct_nearest_sites_iff_dual_spine t R hN z).mp hz
    obtain ⟨d,σ,_,hRed⟩ := actual_origin_nearest_pair_root_frontier t R a b hNe
    let q := (P⁻¹*(d:SL(2,ℝ))) • z
    have hq : q ∈ frontier (originHeightCell Δ P) := (hRed z hTie hMax).1
    refine ⟨q,hq,?_⟩
    have hAct : P • q = d • z := by
      change P • ((P⁻¹*(d:SL(2,ℝ))) • z) = (d:SL(2,ℝ)) • z
      rw [mul_smul,smul_inv_smul]
    change π (P • q) = π z
    rw [hAct]
    exact WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ d z

end WP.V5.Brownian.BC
