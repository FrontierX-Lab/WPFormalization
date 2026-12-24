import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinDualCenters
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinContactChord
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicOpenEdgeSites

/-! The actual ordinary seams have their true two-site dual Voronoï edges.
This includes the edges from cubic centers to the ideal folded leaf cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- Both endpoints of a true ordinary seam are original decorated origin
sites, including when one neighboring tile is a folded leaf. -/
theorem actual_finite_ordinary_seam_origin_sites (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hS : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let G := finiteOriginKleinTileCorner t R (v,d)
    ∃ a b : Δ, originKleinPole (M a) = G j ∧ originKleinPole (M b) = G (j+1) ∧
      originKleinPole (M a) ≠ originKleinPole (M b) := by
  intro Δ i C M G
  let H := finiteOriginKleinTileCorner t R (w,d)
  have hAdj := actual_finite_klein_seam_corners R.geometry.atlas v w j k hS
    (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) (d:SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
  have hNe : G j ≠ G (j+1) := by
    intro h
    have hr : 0 < orient (G j) (G (j+1)) (G (j+2)) := hAdj.2.2.1
    rw [h,orient] at hr
    simp at hr
  suffices h : (∃ a : Δ, originKleinPole (M a) = G j) ∧
      (∃ b : Δ, originKleinPole (M b) = G (j+1)) by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
    exact ⟨a,b,ha,hb,by rwa [ha,hb]⟩
  rcases actual_finiteAtlas_ordinary_side_has_cubic t.val hN v w j k hS with hv | hw
  · exact ⟨actual_finite_klein_decorated_corner_has_site t R v d j (.inr hv),
      actual_finite_klein_decorated_corner_has_site t R v d (j+1) (.inr hv)⟩
  · rw [show G j = H (k+1) from hAdj.1,show G (j+1) = H k from hAdj.2.1]
    exact ⟨actual_finite_klein_decorated_corner_has_site t R w d (k+1) (.inr hw),
      actual_finite_klein_decorated_corner_has_site t R w d k (.inr hw)⟩

/-- On the realized quotient, the finite part of the true dual chord of
an ordinary seam is exactly the tie of its two decorated origin sites
against the entire original deck group. -/
theorem actual_finite_ordinary_seam_dual_eq_voronoi (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) (z : ℍ) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let G := finiteOriginKleinTileCorner t R (v,d)
    ∀ a b : Δ, originKleinPole (M a) = G j → originKleinPole (M b) = G (j+1) →
    (klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (v,d)) (finiteOriginKleinDualCenter t R (w,d)) ↔
      (M a • z).im = (M b • z).im ∧ ∀ e : Δ, (M e • z).im ≤ (M a • z).im) := by
  intro Δ i C M G a b ha hb
  let S := finiteOriginKleinChart t R v
  let T := finiteOriginKleinChart t R w
  let H := finiteOriginKleinTileCorner t R (w,d)
  let P := finiteOriginKleinAtlasPlane t R (v,d)
  let Q := finiteOriginKleinAtlasPlane t R (w,d)
  let p := finiteOriginKleinDualCenter t R (v,d)
  let q := finiteOriginKleinDualCenter t R (w,d)
  let W := finiteOriginKleinWeight t R
  let Z := kleinDenom z/z.im
  have hZ : 0 < Z := div_pos (kleinDenom_pos z) z.im_pos
  obtain ⟨hp,hP,_⟩ := actual_finite_atlas_plane_eq_dual_support t R (v,d)
  obtain ⟨hq,hQ,_⟩ := actual_finite_atlas_plane_eq_dual_support t R (w,d)
  change 0 < P 0 at hp
  change 0 < Q 0 at hq
  have hPx (x : ℂ) : P x = kleinPhysicalSupport p (P 0) x := congrFun hP x
  have hQx (x : ℂ) : Q x = kleinPhysicalSupport q (Q 0) x := congrFun hQ x
  have hS := finiteOriginKleinChart_mk t R v
  have hT := finiteOriginKleinChart_mk t R w
  have hAdj := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide S T
    (d:SL(2,ℝ)) hS hT
  have h₀ : G j = H (k+1) := hAdj.1
  have h₁ : G (j+1) = H k := hAdj.2.1
  have hValP (m : Fin 3) : P (G m) = W (G m) := finiteOriginKleinTilePlane_eval t R _ m
  have hValQ (m : Fin 3) : Q (H m) = W (H m) := finiteOriginKleinTilePlane_eval t R _ m
  have hWeight (e : Δ) : W (originKleinPole (M e)) = originKleinDecoration (M e) :=
    finiteOriginKleinWeight_at_site t R e
  have hVal (e : Δ) (m n : Fin 3) (he : originKleinPole (M e) = G m) (hf : G m = H n) :
      P (originKleinPole (M e)) = originKleinDecoration (M e) ∧
        Q (originKleinPole (M e)) = originKleinDecoration (M e) := by
    constructor
    · rw [he,hValP,←he,hWeight]
    · rw [he,hf,hValQ,←hf,←he,hWeight]
  have hVa := hVal a j (k+1) ha h₀
  have hVb := hVal b (j+1) k hb h₁
  change klein z ∈ segment ℝ p q ↔ _
  constructor
  · intro hz
    obtain ⟨c,hc,s,t',hs,ht,hst,hMix⟩ := (kleinPhysicalSupport_convex_center p q (klein z) hp hq).mp hz
    let δ := Z/c
    have hδ : 0 < δ := div_pos hZ hc
    have hScale : Z/δ = c := by dsimp only [δ]; field_simp [hZ.ne',hc.ne']
    have he (x : ℂ) : originKleinSupportPlane z δ x = s*P x+t'*Q x := by
      rw [originKleinSupportPlane_eq_physical,show (kleinDenom z/z.im)/δ = c from hScale,hMix]
      rw [←hPx x,←hQx x]
    have hTie (e : Δ) (hP' : P (originKleinPole (M e)) = originKleinDecoration (M e))
        (hQ' : Q (originKleinPole (M e)) = originKleinDecoration (M e)) :
        1/(M e • z).im = δ :=
      (originKleinSupportPlane_eq_decoration_iff (M e) z hδ).mp (by rw [he,hP',hQ',←add_mul,hst,one_mul])
    have hab := hTie a hVa.1 hVa.2
    have hbb := hTie b hVb.1 hVb.2
    refine ⟨inv_injective (by simpa only [one_div] using hab.trans hbb.symm),fun e => ?_⟩
    have ep := actual_origin_klein_deck_le_atlas_plane t R hN (v,d) e
    have eq := actual_origin_klein_deck_le_atlas_plane t R hN (w,d) e
    have hle := add_le_add (mul_le_mul_of_nonneg_left ep hs) (mul_le_mul_of_nonneg_left eq ht)
    rw [←add_mul,hst,one_mul,←he] at hle
    have hRec := (originKleinDecoration_le_support_iff (M e) z hδ).mp hle
    rw [←hab] at hRec
    by_contra! h'
    exact hRec.not_gt (one_div_lt_one_div_of_lt (UpperHalfPlane.im_pos _) h')
  · rintro ⟨hEq,hMax⟩
    let δ := 1/(M a • z).im
    let X := originKleinSupportPlane z δ
    let r := G (j+2)
    let u := H (k+2)
    let F := orient (G j) (G (j+1))
    have hδ : 0 < δ := one_div_pos.mpr (UpperHalfPlane.im_pos _)
    have hr : 0 < F r := hAdj.2.2.1
    have hu : F u < 0 := hAdj.2.2.2
    have hDom (e : Δ) : originKleinDecoration (M e) ≤ X (originKleinPole (M e)) :=
      (originKleinDecoration_le_support_iff (M e) z hδ).mpr
        (one_div_le_one_div_of_le (UpperHalfPlane.im_pos _) (hMax e))
    have hx (e : Δ) (h : (M e • z).im = (M a • z).im) :
        X (originKleinPole (M e)) = originKleinDecoration (M e) :=
      (originKleinSupportPlane_eq_decoration_iff (M e) z hδ).mpr (congrArg (1/·) h)
    have hContact₀ : P (G j) = X (G j) := by rw [←ha,hVa.1,hx a rfl]
    have hContact₁ : P (G (j+1)) = X (G (j+1)) := by rw [←hb,hVb.1,hx b hEq.symm]
    have hLo₀ : P r ≤ X r := (hValP (j+2)).trans_le
      (actual_origin_support_plane_corner_ge_weight t R z δ hδ (v,d) (j+2) hDom)
    have hLo₁ : Q u ≤ X u := (hValQ (k+2)).trans_le
      (actual_origin_support_plane_corner_ge_weight t R z δ hδ (w,d) (k+2) hDom)
    have hStrict : P r < Q r := lt_of_not_ge (fun he =>
      hr.not_ge ((actual_finiteAtlas_ordinary_klein_side_order t R hN v w j k hSide d r).2.mp he))
    let A := (Q r-P r)/F r
    let B := (X r-P r)/F r
    have hA : 0 < A := div_pos (sub_pos.mpr hStrict) hr
    have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hLo₀) hr.le
    have hPQ (x : ℂ) : Q x-P x = A*F x :=
      actual_ordinary_seam_plane_difference t R v w j k hSide S T hS hT d r x hr.ne'
    let X' := kleinTrianglePlane (G 0) (G 1) (G 2) (X (G 0)) (X (G 1)) (X (G 2))
    have hX' : X' = X := originKleinSupportPlane_eq_trianglePlane z δ _ _ _
      (finiteOriginKleinTile_nondegenerate ((d:SL(2,ℝ))*S))
    have hPX (x : ℂ) : X x-P x = B*F x := by
      have h₀' : P (G j) = X' (G j) := by rw [hX']; exact hContact₀
      have h₁' : P (G (j+1)) = X' (G (j+1)) := by rw [hX']; exact hContact₁
      have h := kleinTrianglePlane_seam_difference (G j) (G (j+1)) r hr.ne'
        (G 0) (G 1) (G 2) (G 0) (G 1) (G 2)
        (W (G 0)) (W (G 1)) (W (G 2)) (X (G 0)) (X (G 1)) (X (G 2)) h₀' h₁' x
      change X' x-P x = ((X' r-P r)/F r)*F x at h
      rw [hX'] at h
      exact h
    have hBA : B ≤ A := by
      by_contra! hbad
      have he : X u-Q u = (B-A)*F u := by linear_combination hPX u-hPQ u
      have hn : 0 ≤ X u-Q u := sub_nonneg.mpr hLo₁
      rw [he] at hn
      exact hn.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr hbad) hu)
    let θ := B/A
    have hθ : 0 ≤ θ := div_nonneg hB hA.le
    have hθ' : θ ≤ 1 := (div_le_one hA).mpr hBA
    have hScale : θ*A = B := div_mul_cancel₀ _ hA.ne'
    apply (kleinPhysicalSupport_convex_center p q (klein z) hp hq).mpr
    refine ⟨Z/δ,div_pos hZ hδ,1-θ,θ,sub_nonneg.mpr hθ',hθ,by ring,fun x => ?_⟩
    rw [←hPx x,←hQx x,←originKleinSupportPlane_eq_physical]
    change X x = (1-θ)*P x+θ*Q x
    linear_combination hPX x-θ*hPQ x-F x*hScale

end WP.V5.Brownian.BC
