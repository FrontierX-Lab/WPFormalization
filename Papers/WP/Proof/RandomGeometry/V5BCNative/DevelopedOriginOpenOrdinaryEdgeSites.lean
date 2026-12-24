import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinDualEdge

/-! The relative interior of any original dual edge, including leaves, has
exactly the two actual nearest sites of its ordinary seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- Every finite point of the open dual chord has exactly the two nearest
origin poles of its true ordinary seam, including on a folded leaf ray. -/
theorem actual_finite_open_ordinary_dual_edge_exactly_two_sites (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let G := finiteOriginKleinTileCorner t R (v,d)
    let p := finiteOriginKleinDualCenter t R (v,d)
    let q := finiteOriginKleinDualCenter t R (w,d)
    ∃ a b : Δ, originKleinPole (M a) = G j ∧ originKleinPole (M b) = G (j+1) ∧
      originKleinPole (M a) ≠ originKleinPole (M b) ∧
      ∀ z : ℍ, klein z ∈ segment ℝ p q → klein z ≠ p → klein z ≠ q →
        (∀ e : Δ, (M e • z).im ≤ (M a • z).im) ∧
        ∀ e : Δ, (M e • z).im = (M a • z).im ↔
          originKleinPole (M e) = originKleinPole (M a) ∨
            originKleinPole (M e) = originKleinPole (M b) := by
  intro Δ i C M G p q
  let H := finiteOriginKleinTileCorner t R (w,d)
  let P := finiteOriginKleinAtlasPlane t R (v,d)
  let Q := finiteOriginKleinAtlasPlane t R (w,d)
  let W := finiteOriginKleinWeight t R
  obtain ⟨hP₀,hP,_⟩ := actual_finite_atlas_plane_eq_dual_support t R (v,d)
  obtain ⟨hQ₀,hQ,_⟩ := actual_finite_atlas_plane_eq_dual_support t R (w,d)
  change 0 < P 0 at hP₀
  change 0 < Q 0 at hQ₀
  have hPx (x : ℂ) : P x = kleinPhysicalSupport p (P 0) x := congrFun hP x
  have hQx (x : ℂ) : Q x = kleinPhysicalSupport q (Q 0) x := congrFun hQ x
  obtain ⟨a,b,ha,hb,hNe⟩ := actual_finite_ordinary_seam_origin_sites t R hN v w j k hSide d
  have hAdj := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide
    (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) (d:SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
  have h₀ : G j = H (k+1) := hAdj.1
  have h₁ : G (j+1) = H k := hAdj.2.1
  have hG (m : Fin 3) : P (G m) = W (G m) := finiteOriginKleinTilePlane_eval t R _ m
  have hH (m : Fin 3) : Q (H m) = W (H m) := finiteOriginKleinTilePlane_eval t R _ m
  have hW (e : Δ) : W (originKleinPole (M e)) = originKleinDecoration (M e) :=
    finiteOriginKleinWeight_at_site t R e
  refine ⟨a,b,ha,hb,hNe,fun z hz hzP hzQ => ?_⟩
  let Z := kleinDenom z/z.im
  have hZ : 0 < Z := div_pos (kleinDenom_pos z) z.im_pos
  obtain ⟨c,hc,s,t',hs,ht,hst,hMix⟩ := (kleinPhysicalSupport_convex_center p q (klein z) hP₀ hQ₀).mp hz
  obtain ⟨hScale,hCenter⟩ := (kleinPhysicalSupport_eq_combination_iff p q (klein z) (P 0) (Q 0) c s t').mp hMix
  have hs' : 0 < s := by
    refine lt_of_le_of_ne hs (fun he => hzQ ?_)
    have hT : t' = 1 := by linarith only [hst,he]
    simp only [←he,hT,zero_mul,one_mul,zero_smul,zero_add] at hScale hCenter
    rw [hScale] at hCenter
    exact smul_right_injective ℂ hQ₀.ne' hCenter
  have ht' : 0 < t' := by
    refine lt_of_le_of_ne ht (fun he => hzP ?_)
    have hS : s = 1 := by linarith only [hst,he]
    simp only [←he,hS,zero_mul,one_mul,zero_smul,add_zero] at hScale hCenter
    rw [hScale] at hCenter
    exact smul_right_injective ℂ hP₀.ne' hCenter
  let δ := Z/c
  have hδ : 0 < δ := div_pos hZ hc
  have hD : Z/δ = c := by dsimp only [δ]; field_simp [hZ.ne',hc.ne']
  have hX (x : ℂ) : originKleinSupportPlane z δ x = s*P x+t'*Q x := by
    rw [originKleinSupportPlane_eq_physical,show (kleinDenom z/z.im)/δ = c from hD,hMix,←hPx x,←hQx x]
  have hU (e : Δ) (m n : Fin 3) (he : originKleinPole (M e) = G m) (hm : G m = H n) :
      1/(M e • z).im = δ := by
    apply (originKleinSupportPlane_eq_decoration_iff (M e) z hδ).mp
    rw [hX,he,hG,hm,hH,←add_mul,hst,one_mul,←hm,←he,hW]
  have hRec := hU a j (k+1) ha h₀
  refine ⟨((actual_finite_ordinary_seam_dual_eq_voronoi t R hN v w j k hSide d z a b ha hb).mp hz).2,
    fun e => ?_⟩
  constructor
  · intro hEq
    let r := originKleinPole (M e)
    let D := originKleinDecoration (M e)
    have h₀' : D ≤ P r := actual_origin_klein_deck_le_atlas_plane t R hN (v,d) e
    have h₁' : D ≤ Q r := actual_origin_klein_deck_le_atlas_plane t R hN (w,d) e
    have hE : originKleinSupportPlane z δ r = D :=
      (originKleinSupportPlane_eq_decoration_iff (M e) z hδ).mpr (by rw [hEq,hRec])
    rw [hX] at hE
    have hp : P r = D := by
      by_contra! he
      have hL := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_ne h₀' he.symm) hs')
        (mul_le_mul_of_nonneg_left h₁' ht)
      rw [hE,←add_mul,hst,one_mul] at hL
      exact (lt_irrefl _) hL
    have hq : Q r = D := by
      by_contra! he
      have hL := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₀' hs)
        (mul_lt_mul_of_pos_left (lt_of_le_of_ne h₁' he.symm) ht')
      rw [hE,←add_mul,hst,one_mul] at hL
      exact (lt_irrefl _) hL
    have hOrd := actual_finiteAtlas_ordinary_klein_side_order t R hN v w j k hSide d r
    have hO : orient (G j) (G (j+1)) r = 0 :=
      le_antisymm (hOrd.2.mp (hq.trans hp.symm).le) (hOrd.1.mp (hp.trans hq.symm).le)
    rw [ha,hb]
    exact originKlein_ideal_point_on_line (finiteOriginKleinTileCorner_norm t R (v,d) j)
      (finiteOriginKleinTileCorner_norm t R (v,d) (j+1)) (originKleinPole_norm _) (by rwa [←ha,←hb]) hO
  · intro h
    have hr : 1/(M e • z).im = δ := by
      rcases h with he | he
      · exact hU e j (k+1) (he.trans ha) h₀
      · exact hU e (j+1) k (he.trans hb) h₁
    exact inv_injective (by simpa only [one_div] using hr.trans hRec.symm)

end WP.V5.Brownian.BC
