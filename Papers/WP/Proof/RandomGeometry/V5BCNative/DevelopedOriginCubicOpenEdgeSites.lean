import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedEdge

/-! An original open cubic red edge has only its two actual nearest ideal sites. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem unit_ideal_points_on_line {a b c : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hne : a ≠ b) (he : orient a b c = 0) :
    c = a ∨ c = b := by
  let v := b-a
  let w := c-a
  have hV : v ≠ 0 := sub_ne_zero.mpr hne.symm
  have hO : v.re*w.im-v.im*w.re = 0 := he
  have hVec : ∃ s : ℝ, w = s • v := by
    by_cases hR : v.re = 0
    · have hI : v.im ≠ 0 := by
        intro hi
        exact hV (Complex.ext hR hi)
      rw [hR,zero_mul,zero_sub,neg_eq_zero] at hO
      have hW := (mul_eq_zero.mp hO).resolve_left hI
      refine ⟨w.im/v.im,?_⟩
      apply Complex.ext
      · simp only [Complex.smul_re,smul_eq_mul,hR,mul_zero,hW]
      · simp only [Complex.smul_im,smul_eq_mul,div_mul_cancel₀ _ hI]
    · refine ⟨w.re/v.re,?_⟩
      apply Complex.ext
      · simp only [Complex.smul_re,smul_eq_mul,div_mul_cancel₀ _ hR]
      · simp only [Complex.smul_im,smul_eq_mul]
        field_simp [hR]
        linear_combination hO
  obtain ⟨s,hs⟩ := hVec
  have hC : c = a+s • v := by
    change c-a = s • v at hs
    exact sub_eq_iff_eq_add'.mp hs
  have hB : b = a+v := by simp [v]
  have hNorm (c : ℂ) (h : ‖c‖ = 1) : c.re^2+c.im^2 = 1 := by
    have h' := congrArg (fun x : ℝ => x^2) h
    rw [Complex.sq_norm,Complex.normSq_apply] at h'
    simpa only [pow_two,one_mul] using h'
  have hAq := hNorm a ha
  have hBq := hNorm b hb
  have hCq := hNorm c hc
  rw [hC] at hCq
  rw [hB] at hBq
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    at hCq hBq
  have hVpos : 0 < v.re^2+v.im^2 := by
    by_cases hv : v.re = 0
    · have hi : v.im ≠ 0 := fun he => hV (Complex.ext hv he)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg _)
  have hEq : s*(s-1)*(v.re^2+v.im^2) = 0 := by
    linear_combination hCq-s*hBq+(s-1)*hAq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hVpos.ne') with h₀ | h₁
  · exact Or.inl (by simp [hC,h₀])
  · exact Or.inr (by simp [hC,sub_eq_zero.mp h₁,v])

/-- A Klein line through two distinct ideal points has those two ideal
points as its whole intersection with the unit circle. -/
theorem originKlein_ideal_point_on_line {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hne : a ≠ b) (he : orient a b c = 0) : c = a ∨ c = b :=
  unit_ideal_points_on_line ha hb hc hne he


theorem originKleinSupportPlane_eq_decoration_iff (M : SL(2,ℝ)) (z : ℍ) {h : ℝ}
    (hh : 0 < h) :
    originKleinSupportPlane z h (originKleinPole M) = originKleinDecoration M ↔
      1/(M • z).im = h := by
  let w := originKleinDecoration M
  have hW : 0 < w := originKleinDecoration_pos M
  have hInv := (eq_div_iff hW.ne').mp (origin_horocycle_inverse_height_klein M z)
  change (kleinDenom z/z.im)*(1-(klein z*star (originKleinPole M)).re)/h = w ↔ _
  rw [←hInv,div_eq_iff hh.ne',mul_comm w]
  exact mul_left_inj' hW.ne'

/-- Away from its endpoints a genuine cubic edge has exactly its two
physical ideal poles as nearest origin sites. Copies in the same cusp
stabilizer still represent one site. -/
theorem actual_adjacent_open_cubic_edge_exactly_two_sites (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (hW : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (a : Δ) := C⁻¹*((a⁻¹:Δ):SL(2,ℝ))
    let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
    let D := (d:SL(2,ℝ))*finiteOriginKleinChart t R w
    let p := Real.sin ab.1 / Real.sin (ab.1+ab.2)
    let q := Real.sin ef.1 / Real.sin (ef.1+ef.2)
    ∃ (z y : ℍ) (a b : Δ),
      z.re = p*Real.cos ab.2 ∧ z.im = p*Real.sin ab.2 ∧
      y.re = q*Real.cos ef.2 ∧ y.im = q*Real.sin ef.2 ∧
      originKleinPole (M a) = finiteOriginKleinTileCorner t R (v,d) j ∧
      originKleinPole (M b) = finiteOriginKleinTileCorner t R (v,d) (j+1) ∧
      originKleinPole (M a) ≠ originKleinPole (M b) ∧
      ∀ u : ℍ, klein u ∈ segment ℝ (klein (B • z)) (klein (D • y)) →
        u ≠ B • z → u ≠ D • y →
        (∀ e : Δ, (M e • u).im ≤ (M a • u).im) ∧
        ∀ e : Δ, (M e • u).im = (M a • u).im ↔
          originKleinPole (M e) = originKleinPole (M a) ∨
          originKleinPole (M e) = originKleinPole (M b) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Δ i C M B D p q
  let S := finiteOriginKleinChart t R v
  let T := finiteOriginKleinChart t R w
  let G := finiteOriginKleinTileCorner t R (v,d)
  let H := finiteOriginKleinTileCorner t R (w,d)
  let P := finiteOriginKleinAtlasPlane t R (v,d)
  let Q := finiteOriginKleinAtlasPlane t R (w,d)
  let W := finiteOriginKleinWeight t R
  let L : LambdaTriple := fun i => finiteOriginScale t.val * vertexLambdas (.inl t.val) v i
  let K : LambdaTriple := fun i => finiteOriginScale t.val * vertexLambdas (.inl t.val) w i
  have hS := finiteOriginKleinChart_mk t R v
  have hT := finiteOriginKleinChart_mk t R w
  obtain ⟨z,y,a,b,hzr,hzi,hyr,hyi,ha,hb,hNe,hEdge⟩ :=
    actual_adjacent_cubic_red_edge_eq_voronoi t R hN v w ab ef hV hW j k hSide d
  obtain ⟨z',hzr',hzi',h₀,hP⟩ := actual_finite_cubic_tile_plane_eq_support t R v ab hV S hS d
  obtain ⟨y',hyr',hyi',h₁,hQ⟩ := actual_finite_cubic_tile_plane_eq_support t R w ef hW T hT d
  have hz' : z' = z := UpperHalfPlane.ext (Complex.ext (hzr'.trans hzr.symm) (hzi'.trans hzi.symm))
  have hy' : y' = y := UpperHalfPlane.ext (Complex.ext (hyr'.trans hyr.symm) (hyi'.trans hyi.symm))
  subst z' y'
  let h := cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • (B • z)).im
  let h' := cubicOriginHeight K 2/((D*triangleCornerSL 2)⁻¹ • (D • y)).im
  have hEqP : P = originKleinSupportPlane (B • z) h := hP
  have hEqQ : Q = originKleinSupportPlane (D • y) h' := hQ
  have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide
    S T (d:SL(2,ℝ)) hS hT
  have hOne : G j = H (k+1) := hSeam.1
  have hTwo : G (j+1) = H k := hSeam.2.1
  have hValP (i : Fin 3) : P (G i) = W (G i) := finiteOriginKleinTilePlane_eval t R B i
  have hValQ (i : Fin 3) : Q (H i) = W (H i) := finiteOriginKleinTilePlane_eval t R D i
  have hDec (e : Δ) : W (originKleinPole (M e)) = originKleinDecoration (M e) :=
    finiteOriginKleinWeight_at_site t R e
  have ha' : originKleinPole (M a) = G j := ha
  have hb' : originKleinPole (M b) = G (j+1) := hb
  refine ⟨z,y,a,b,hzr,hzi,hyr,hyi,ha,hb,hNe,fun u hu hu₀ hu₁ => ?_⟩
  obtain ⟨s,α,β,hs,hα,hβ,hab,hMix⟩ :=
    originKleinSupportPlane_geodesic_segment (B • z) (D • y) u h h' h₀ h₁ hu
  have hBothPos : 0 < α ∧ 0 < β := by
    constructor
    · refine lt_of_le_of_ne hα (fun he => ?_)
      have he' : β = 1 := by linarith only [hab,he]
      have hr := originKleinSupportPlane_combo_mem_geodesic_segment
        (D • y) (D • y) u h' h' s h₁ h₁ hs 0 1 le_rfl zero_le_one (by
          intro r
          have h := hMix r
          simpa only [←he,he',zero_mul,one_mul,zero_add] using h)
      rw [segment_same,Set.mem_singleton_iff] at hr
      exact hu₁ (klein_injective hr)
    · refine lt_of_le_of_ne hβ (fun he => ?_)
      have he' : α = 1 := by linarith only [hab,he]
      have hr := originKleinSupportPlane_combo_mem_geodesic_segment
        (B • z) (B • z) u h h s h₀ h₀ hs 1 0 zero_le_one le_rfl (by
          intro r
          have h := hMix r
          simpa only [←he,he',zero_mul,one_mul,add_zero] using h)
      rw [segment_same,Set.mem_singleton_iff] at hr
      exact hu₀ (klein_injective hr)
  have hTies (e : Δ) (l m : Fin 3) (he : originKleinPole (M e) = G l) (hm : G l = H m) :
      1/(M e • u).im = s := by
    apply (originKleinSupportPlane_eq_decoration_iff (M e) u hs).mp
    rw [hMix,←hEqP,←hEqQ,he,hValP,hm,hValQ,←add_mul,hab,one_mul,←hm,←he,hDec]
  have haR := hTies a j (k+1) ha' hOne
  have hBest := ((hEdge u).mp hu).2
  refine ⟨hBest,fun e => ?_⟩
  constructor
  · intro hEq
    let r := originKleinPole (M e)
    let c := originKleinDecoration (M e)
    have hp : c ≤ P r := actual_origin_klein_deck_le_atlas_plane t R hN (v,d) e
    have hq : c ≤ Q r := actual_origin_klein_deck_le_atlas_plane t R hN (w,d) e
    have hE : originKleinSupportPlane u s r = c :=
      (originKleinSupportPlane_eq_decoration_iff (M e) u hs).mpr (by rw [hEq,haR])
    rw [hMix,←hEqP,←hEqQ] at hE
    have hEqual₀ : P r = c := by
      by_contra! hn
      have hs := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_ne hp (Ne.symm hn)) hBothPos.1)
        (mul_le_mul_of_nonneg_left hq hβ)
      rw [hE,←add_mul,hab,one_mul] at hs
      exact (lt_irrefl _) hs
    have hEqual₁ : Q r = c := by
      by_contra! hn
      have hs := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp hα)
        (mul_lt_mul_of_pos_left (lt_of_le_of_ne hq (Ne.symm hn)) hBothPos.2)
      rw [hE,←add_mul,hab,one_mul] at hs
      exact (lt_irrefl _) hs
    let m := G (j+2)
    have hM : 0 < orient (G j) (G (j+1)) m := hSeam.2.2.1
    have hP' : P m < Q m :=
      actual_cubic_seam_third_plane_strict t R v w ab ef hV hW j k hSide S T hS hT d
    have hK : 0 < (Q m-P m)/orient (G j) (G (j+1)) m := div_pos (sub_pos.mpr hP') hM
    have hS' : Q r-P r = ((Q m-P m)/orient (G j) (G (j+1)) m)*orient (G j) (G (j+1)) r :=
      actual_ordinary_seam_plane_difference t R v w j k hSide S T hS hT d m r hM.ne'
    rw [hEqual₀,hEqual₁,sub_self] at hS'
    have hCol := (mul_eq_zero.mp hS'.symm).resolve_left hK.ne'
    rw [ha',hb']
    exact unit_ideal_points_on_line (finiteOriginKleinTileCorner_norm t R (v,d) j)
      (finiteOriginKleinTileCorner_norm t R (v,d) (j+1)) (originKleinPole_norm _)
      (by rwa [←ha',←hb']) hCol
  · intro he
    have hr : 1/(M e • u).im = s := by
      rcases he with he | he
      · exact hTies e j (k+1) (he.trans ha') hOne
      · exact hTies e (j+1) k (he.trans hb') hTwo
    simpa only [one_div,inv_inj] using hr.trans haR.symm

end WP.V5.Brownian.BC
