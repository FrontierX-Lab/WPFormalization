import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinContactInterior
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicOpenEdgeSites

/-! A finite two-site point comes from the actual atlas: either a cubic point,
or an ordinary seam whose endpoint pair is the same two origin sites. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem midpoint_distinct_ideal_points_mem_ball {a b : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hne : a ≠ b) : (1/2:ℝ) • a+(1/2:ℝ) • b ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,←sq_lt_sq₀ (norm_nonneg _) zero_le_one,←Complex.normSq_eq_norm_sq]
  have ha' : a.re^2+a.im^2 = 1 := by
    have h := congrArg (fun x : ℝ => x^2) ha
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    simpa only [pow_two,one_mul] using h
  have hb' : b.re^2+b.im^2 = 1 := by
    have h := congrArg (fun x : ℝ => x^2) hb
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    simpa only [pow_two,one_mul] using h
  have hDiff : 0 < (a.re-b.re)^2+(a.im-b.im)^2 := by
    by_cases hr : a.re = b.re
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr fun hi => hne (Complex.ext hr hi)))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hr)) (sq_nonneg _)
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul]
  nlinarith only [ha',hb',hDiff]

/-- A positive actual support meeting two distinct original sites either
comes from an original cubic, or has the same ideal endpoints as an actual
ordinary atlas seam. The conclusion searches the original atlas only. -/
theorem actual_origin_two_site_support_cubic_or_ordinary_side (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) (z : ℍ) (h : ℝ) (hh : 0 < h)
    (a b : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let X := originKleinSupportPlane z h
    let u := originKleinPole (M a)
    let v := originKleinPole (M b)
    u ≠ v →
    (∀ e : Δ, originKleinDecoration (M e) ≤ X (originKleinPole (M e))) →
    X u = originKleinDecoration (M a) → X v = originKleinDecoration (M b) →
    (∃ (A : Vertex (.inl t.val) × Δ) (ab : ℝ × ℝ) (y : ℍ),
      vertexAngles (.inl t.val) A.1 = some ab ∧
      y.re = (Real.sin ab.1/Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      y.im = (Real.sin ab.1/Real.sin (ab.1+ab.2))*Real.sin ab.2 ∧
      z = ((A.2:SL(2,ℝ))*finiteOriginKleinChart t R A.1) • y) ∨
    ∃ (A : Vertex (.inl t.val) × Δ) (j : Fin 3),
      let G := finiteOriginKleinTileCorner t R A
      ((u = G j ∧ v = G (j+1)) ∨ (u = G (j+1) ∧ v = G j)) ∧
      ((∃ w k, AdjacentSides (.inl t.val) A.1 j w k) ∨
        (∃ w k, AdjacentSides (.inl t.val) w k A.1 j)) := by
  intro Δ i C M X u v hNe hAll hu hv
  let q := (1/2:ℝ) • u+(1/2:ℝ) • v
  let E := segment ℝ u v
  have hNorm₀ : ‖u‖ = 1 := originKleinPole_norm _
  have hNorm₁ : ‖v‖ = 1 := originKleinPole_norm _
  have hq : q ∈ ball (0:ℂ) 1 := midpoint_distinct_ideal_points_mem_ball hNorm₀ hNorm₁ hNe
  have hqE : q ∈ E := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hDom := actual_origin_support_plane_dominates_roof t R hN z h hh hAll
  have hContact : ∀ p ∈ ball (0:ℂ) 1, p ∈ E → finiteOriginKleinRoof t R p = X p :=
    actual_origin_roof_contact_on_active_ideal_chord t R hN z h hh a b hAll hu hv
  by_cases hCubic : ∃ (A : Vertex (.inl t.val) × Δ) (ab : ℝ × ℝ) (y : ℍ),
      vertexAngles (.inl t.val) A.1 = some ab ∧
      y.re = (Real.sin ab.1/Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      y.im = (Real.sin ab.1/Real.sin (ab.1+ab.2))*Real.sin ab.2 ∧
      z = ((A.2:SL(2,ℝ))*finiteOriginKleinChart t R A.1) • y
  · exact Or.inl hCubic
  have hNo (A : Vertex (.inl t.val) × Δ) (p : ℂ) (hpE : p ∈ E) :
      p ∉ interior (finiteOriginKleinAtlasTile t R A) := by
    intro hpI
    have hpB : p ∈ ball (0:ℂ) 1 := (interior_subset hpI).1
    obtain ⟨ab,y,ha,hyR,hyI,hy⟩ :=
      actual_origin_support_interior_contact_is_cubic t R hN z h hh A hpI hDom (hContact p hpB hpE)
    exact hCubic ⟨A,ab,y,ha,hyR,hyI,hy⟩
  obtain ⟨A,hA⟩ := finiteOriginKleinAtlasTiles_cover t R q hq
  let G := finiteOriginKleinTileCorner t R A
  obtain ⟨j,hj⟩ := (finiteOriginKleinAtlasTile_interior_or_side t R A hA).resolve_left (hNo A q hqE)
  let orientSide := orient (G j) (G (j+1))
  have hZero : orient (G j) (G (j+1)) q = 0 := hj
  obtain ⟨B,k,h₀,h₁,_⟩ := actual_finiteAtlas_klein_side_partner t R hN A j
  obtain ⟨ε,hε,hNear⟩ := finiteOriginKleinAtlasTile_side_neighborhood t R A B j k h₀ h₁ hA hj
  have hCont : Continuous orientSide := by
    change Continuous (fun x => orient (G j) (G (j+1)) x)
    unfold orient cross
    fun_prop
  have hLocal (p : ℂ) (hp : p ∈ ball q ε) (hpB : p ∈ ball (0:ℂ) 1) (hpE : p ∈ E) :
      orientSide p = 0 := by
    have hNB : ball q ε ∩ ball (0:ℂ) 1 ∈ 𝓝 p :=
      (isOpen_ball.inter isOpen_ball).mem_nhds ⟨hp,hpB⟩
    rcases lt_trichotomy (orientSide p) 0 with hn | hzero | hpos
    · have hN₁ : {q | orientSide q < 0} ∈ 𝓝 p :=
        (isOpen_lt hCont continuous_const).mem_nhds hn
      have h := mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (inter_mem hNB hN₁)
        (fun r hr => (hNear r hr.1.1 hr.1.2).2.mpr (le_of_lt hr.2)))
      exact (hNo B p hpE h).elim
    · exact hzero
    · have hN₁ : {q | 0 < orientSide q} ∈ 𝓝 p :=
        (isOpen_lt continuous_const hCont).mem_nhds hpos
      have h := mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (inter_mem hNB hN₁)
        (fun r hr => (hNear r hr.1.1 hr.1.2).1.mpr (le_of_lt hr.2)))
      exact (hNo A p hpE h).elim
  have hLine (p : ℂ) (hp : p ∈ E) : orientSide p = 0 := by
    let path (s : ℝ) := (1-s) • q+s • p
    have hPath : Continuous path := by dsimp only [path]; fun_prop
    have hZ : path 0 = q := by simp [path]
    have hNhd : path ⁻¹' (ball q ε ∩ ball (0:ℂ) 1) ∈ 𝓝 (0:ℝ) :=
      hPath.continuousAt (by simpa only [hZ] using
        (isOpen_ball.inter isOpen_ball).mem_nhds ⟨mem_ball_self hε,hq⟩)
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNhd
    let s := min r 1 / 2
    have hs : 0 < s := half_pos (lt_min hr zero_lt_one)
    have hsR : s < r := by
      have hm := min_le_left r 1
      dsimp only [s]
      linarith only [hm,hr]
    have hs₁ : s ≤ 1 := by
      have hm := min_le_right r 1
      dsimp only [s]
      linarith only [hm]
    have hsB : s ∈ ball (0:ℝ) r := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hs]
      exact hsR
    have hPathE : path s ∈ E := (convex_segment (𝕜 := ℝ) u v).segment_subset hqE hp
      ⟨1-s,s,sub_nonneg.mpr hs₁,hs.le,by ring,rfl⟩
    have he := hLocal (path s) (hBall hsB).1 (hBall hsB).2 hPathE
    change orient (G j) (G (j+1)) ((1-s) • q+s • p) = 0 at he
    rw [orient_combo _ _ _ _ _ _ (by ring),hZero,mul_zero,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left hs.ne'
  have hDifferent : G j ≠ G (j+1) := by
    intro he
    have h := finiteOriginKleinTileCorner_orient_pos t R A j
    change 0 < orient (G j) (G (j+1)) (G (j+2)) at h
    rw [he,orient] at h
    simp at h
  have huSide := originKlein_ideal_point_on_line (finiteOriginKleinTileCorner_norm t R A j)
    (finiteOriginKleinTileCorner_norm t R A (j+1)) hNorm₀ hDifferent (hLine u (left_mem_segment ℝ u v))
  have hvSide := originKlein_ideal_point_on_line (finiteOriginKleinTileCorner_norm t R A j)
    (finiteOriginKleinTileCorner_norm t R A (j+1)) hNorm₁ hDifferent (hLine v (right_mem_segment ℝ u v))
  have hMatch : (u = G j ∧ v = G (j+1)) ∨ (u = G (j+1) ∧ v = G j) := by
    rcases huSide with hu | hu <;> rcases hvSide with hv | hv
    · exact (hNe (hu.trans hv.symm)).elim
    · exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨hu,hv⟩
    · exact (hNe (hu.trans hv.symm)).elim
  refine Or.inr ⟨A,j,hMatch,?_⟩
  rcases actual_finiteAtlas_side_incidence t.val A.1 j with hDown | hUp | ⟨hLeaf,hJ⟩
  · exact Or.inl hDown
  · exact Or.inr hUp
  have hAt : G 2 = u ∨ G 2 = v := by
    have hj : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
    rcases hj with rfl | rfl <;> rcases hMatch with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact Or.inr hv.symm
    · exact Or.inl hu.symm
    · exact Or.inl hu.symm
    · exact Or.inr hv.symm
  let l := R.leafLabels.symm ⟨A.1,hLeaf⟩
  let S := finiteOriginKleinChart t R A.1
  have hl : (R.leafLabels l).val = A.1 := congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨A.1,hLeaf⟩)
  have hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart (R.leafLabels l).val := by
    rw [hl]
    exact finiteOriginKleinChart_mk t R A.1
  have hFold : finiteOriginKleinWeight t R (G 2) = 0 :=
    actual_finite_translated_folded_corner_weight_zero t R l S hS A.2
  rcases hAt with he | he
  · rw [he,show u = originKleinPole (M a) from rfl,finiteOriginKleinWeight_at_site t R a] at hFold
    exact ((originKleinDecoration_pos (M a)).ne' hFold).elim
  · rw [he,show v = originKleinPole (M b) from rfl,finiteOriginKleinWeight_at_site t R b] at hFold
    exact ((originKleinDecoration_pos (M b)).ne' hFold).elim

/-- The midpoint of two distinct actual ideal corners is a finite point. -/
theorem klein_ideal_midpoint_mem_ball {a b : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hne : a ≠ b) :
    (1/2:ℝ) • a+(1/2:ℝ) • b ∈ ball (0:ℂ) 1 :=
  midpoint_distinct_ideal_points_mem_ball ha hb hne

end WP.V5.Brownian.BC
