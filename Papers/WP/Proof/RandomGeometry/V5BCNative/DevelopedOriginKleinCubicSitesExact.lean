import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicOpenEdgeSites

/-! At a true cubic point there are exactly three original nearest ideal sites. -/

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

private theorem norm_one_mem_of_mem_ideal_hull {S : Set ℂ} {q : ℂ}
    (hS : ∀ z ∈ S, ‖z‖ = 1) (hq : ‖q‖ = 1) (he : q ∈ convexHull ℝ S) : q ∈ S := by
  by_contra hNot
  let dot (z : ℂ) := q.re*z.re+q.im*z.im
  have hNorm (z : ℂ) (hz : ‖z‖ = 1) : z.re^2+z.im^2 = 1 := by
    have h := congrArg (fun u : ℝ => u^2) hz
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    simpa only [pow_two,one_mul] using h
  have hDot : S ⊆ {z : ℂ | dot z < 1} := by
    intro z hz
    have hn : z ≠ q := fun h => hNot (h ▸ hz)
    have hp := Complex.normSq_pos.mpr (sub_ne_zero.mpr hn)
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hp
    change q.re*z.re+q.im*z.im < 1
    nlinarith only [hNorm q hq,hNorm z (hS z hz),hp]
  have hC : Convex ℝ {z : ℂ | dot z < 1} := by
    intro x hx y hy a b ha hb hab
    change dot x < 1 at hx
    change dot y < 1 at hy
    change dot (a • x+b • y) < 1
    have h : dot (a • x+b • y) = a*dot x+b*dot y := by
      simp only [dot,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
      ring
    rw [h,←hab]
    have hPos : 0 < a ∨ 0 < b := by
      by_contra! hn
      linarith only [hn.1,hn.2,hab]
    rcases hPos with ha' | hb'
    · simpa only [mul_one] using add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
        (mul_le_mul_of_nonneg_left hy.le hb)
    · simpa only [mul_one] using add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le ha)
        (mul_lt_mul_of_pos_left hy hb')
  have heq : dot q < 1 := convexHull_min hDot hC he
  dsimp only [dot] at heq
  nlinarith only [heq,hNorm q hq]

/-- At each actual cubic center, the nearest points of the original
horocycle orbit are exactly the three physical ideal corners of its tile.
Deck representatives of the same ideal point are identified correctly. -/
theorem actual_finite_cubic_exactly_three_site_poles (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
    let G := finiteOriginKleinTileCorner t R (v,d)
    let p := Real.sin ab.1/Real.sin (ab.1+ab.2)
    ∃ (y : ℍ) (h : ℝ),
      y.re = p*Real.cos ab.2 ∧ y.im = p*Real.sin ab.2 ∧ 0 < h ∧
      let Z := B • y
      (∀ e : Δ, h ≤ 1/(M e • Z).im) ∧
      ∀ e : Δ, 1/(M e • Z).im = h ↔ ∃ j : Fin 3, originKleinPole (M e) = G j := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Δ i C M B G p
  let P := finiteOriginKleinAtlasPlane t R (v,d)
  let W := finiteOriginKleinWeight t R
  let S := finiteOriginKleinChart t R v
  let L : LambdaTriple := fun j => finiteOriginScale t.val*vertexLambdas (.inl t.val) v j
  have hS := finiteOriginKleinChart_mk t R v
  obtain ⟨y,hyR,hyI,hh,he⟩ := actual_finite_cubic_tile_plane_eq_support t R v ab hV S hS d
  let Z := B • y
  let h := cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • Z).im
  have hP : P = originKleinSupportPlane Z h := he
  have hPos : 0 < h := hh
  have hAll (e : Δ) : originKleinDecoration (M e) ≤ P (originKleinPole (M e)) :=
    actual_origin_klein_deck_le_atlas_plane t R hN (v,d) e
  have hW (e : Δ) : W (originKleinPole (M e)) = originKleinDecoration (M e) :=
    finiteOriginKleinWeight_at_site t R e
  have hej (j : Fin 3) : P (G j) = W (G j) := finiteOriginKleinTilePlane_eval t R B j
  refine ⟨y,h,hyR,hyI,hPos,?_,?_⟩
  · intro e
    have h := hAll e
    rw [hP] at h
    exact (originKleinDecoration_le_support_iff (M e) Z hPos).mp h
  · intro e
    let q := originKleinPole (M e)
    change 1/(M e • Z).im = h ↔ ∃ j : Fin 3, q = G j
    constructor
    · intro hEq
      have he : P q = originKleinDecoration (M e) := by
        rw [hP]
        exact (originKleinSupportPlane_eq_decoration_iff (M e) Z hPos).mpr hEq
      have hSigns (j : Fin 3) : 0 ≤ orient (G j) (G (j+1)) q := by
        obtain ⟨b,hb⟩ := actual_finiteAtlas_klein_cubic_side_strict t R hN v d (by simp [hV]) j
        have hd : originKleinDecoration (M e) ≤ finiteOriginKleinAtlasPlane t R b q :=
          actual_origin_klein_deck_le_atlas_plane t R hN b e
        rw [←he] at hd
        exact (hb q).mp hd
      let A : Set ℂ := {G 0,G 1,G 2}
      have hQ : q ∈ convexHull ℝ A :=
        triangle_of_orient _ _ _ _ (finiteOriginKleinTileCorner_orient_pos t R (v,d) 0)
          (hSigns 0) (hSigns 1) (hSigns 2)
      have hUnit : ∀ x ∈ A, ‖x‖ = 1 := by
        intro x hx
        rcases hx with rfl | rfl | rfl <;> apply finiteOriginKleinTileCorner_norm t R (v,d)
      have hx := norm_one_mem_of_mem_ideal_hull hUnit (originKleinPole_norm (M e)) hQ
      rcases hx with he | he | he
      · exact ⟨0,he⟩
      · exact ⟨1,he⟩
      · exact ⟨2,he⟩
    · rintro ⟨j,hj⟩
      apply (originKleinSupportPlane_eq_decoration_iff (M e) Z hPos).mp
      change originKleinSupportPlane Z h q = _
      rw [←hP,hj,hej,←hj,hW]

end WP.V5.Brownian.BC
