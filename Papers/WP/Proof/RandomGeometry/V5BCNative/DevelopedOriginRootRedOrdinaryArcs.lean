import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedRay

/-! Both fixed root-frame lifts of every ordinary dual edge are actual
red occurrences, including their half-open folded leaf windows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet WP.Geometry.RetainedSides WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- Every ordinary dual edge has two fixed root-frame red lifts, with
distinct abscissas modulo the original period at each finite point. -/
theorem actual_finite_ordinary_seam_root_red_arcs (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hAdj : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let E := segment ℝ (finiteOriginKleinDualCenter t R (v,d))
      (finiteOriginKleinDualCenter t R (w,d))
    ∃ δ σ : Δ, let N := inFrame P (σ:SL(2,ℝ))
      N 1 0 ≠ 0 ∧ ∀ z : ℍ, klein z ∈ E →
        let x := (P⁻¹*(δ:SL(2,ℝ))) • z
        x ∈ frontier (originHeightCell Δ P) ∧
          (N 1 0*x.re+N 1 1)^2+(N 1 0*x.im)^2 = 1 ∧
          N • x ∈ frontier (originHeightCell Δ P) ∧ (N • x).im = x.im ∧
          ∀ n : ℤ, (N • x).re ≠ x.re+(n:ℝ) := by
  intro Δ P E
  obtain ⟨a,b,ha,hb,hNe⟩ := actual_finite_ordinary_seam_origin_sites t R hN v w j k hAdj d
  obtain ⟨δ,σ,hNz,hRed⟩ := actual_origin_nearest_pair_root_frontier t R a b hNe
  refine ⟨δ,σ,hNz,fun z hz => ?_⟩
  have hz' := (actual_finite_ordinary_seam_dual_eq_voronoi t R hN v w j k hAdj d z a b ha hb).mp hz
  exact hRed z hz'.1 hz'.2

/-- Translate a whole red ray by its original assigned root frame. Its
image has precisely the abscissa interval ending at its ideal pole. -/
theorem finiteOrigin_root_red_ray_abscissas_under_frame (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (u : ℍ) (p : ℂ) (hp : ‖p‖ = 1)
    (S : SL(2,ℝ))
    (hRed : ∀ z : ℍ, klein z ∈ segment ℝ (klein u) p →
      S • z ∈ frontier (originHeightCell R.cusps.lift.group (finiteOriginUnitFrame t R))) :
    let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p
    let r := q.re/(1-q.im)
    let a := (S • u).re
    q ≠ Complex.I ∧ a ≠ r ∧
    (fun z : ℍ => (S • z).re) '' (klein ⁻¹' segment ℝ (klein u) p) =
      {x | ∃ θ ∈ Ico (0:ℝ) 1, x = (1-θ)*a+θ*r} := by
  intro q r a
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  have hp' : p ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hp.le
  have hq : ‖q‖ = 1 := by
    have hMem : q ∈ closedBall (0:ℂ) 1 := kleinAction_maps_closedDisk g hp'
    refine le_antisymm (by simpa only [mem_closedBall,dist_zero_right] using hMem) ?_
    by_contra! hLt
    have hB : q ∈ ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right] using hLt
    let z := kleinHomeomorph.symm ⟨q,hB⟩
    have hz : klein z = q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨q,hB⟩)
    have hBall : klein (S⁻¹ • z) ∈ closedBall (0:ℂ) 1 := by
      simpa only [mem_closedBall,dist_zero_right] using (klein_norm_lt_one (S⁻¹ • z)).le
    have hEq : kleinAction g (klein (S⁻¹ • z)) = kleinAction g p := by
      rw [show kleinAction g (klein (S⁻¹ • z)) = klein (S • (S⁻¹ • z)) from kleinAction_klein g _,
        smul_inv_smul,hz]
    have hP := kleinAction_injOn_closedDisk g hBall hp' hEq
    exact (klein_norm_lt_one (S⁻¹ • z)).ne (hP ▸ hp)
  have hMem (z : ℍ) : klein (S • z) ∈ segment ℝ (klein (S • u)) q ↔
      klein z ∈ segment ℝ (klein u) p := by
    have h := kleinAction_mem_segment_iff g (klein u) p (klein z)
      (klein_norm_lt_one u).le hp.le (klein_norm_lt_one z).le
    rw [kleinAction_klein,kleinAction_klein] at h
    exact h
  have hRed' (z : ℍ) (hz : klein z ∈ segment ℝ (klein (S • u)) q) :
      z ∈ frontier (originHeightCell R.cusps.lift.group (finiteOriginUnitFrame t R)) := by
    have h := hRed (S⁻¹ • z) ((hMem _).mp (by rwa [smul_inv_smul]))
    rwa [smul_inv_smul] at h
  have hEnds := finiteOrigin_root_red_ray_ideal_abscissa t R (S • u) q hq hRed'
  refine ⟨hEnds.1,hEnds.2,?_⟩
  calc
    _ = UpperHalfPlane.re '' (klein ⁻¹' segment ℝ (klein (S • u)) q) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨S • z,(hMem z).mpr hz,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        refine ⟨S⁻¹ • z,(hMem _).mp (by rwa [smul_inv_smul]),?_⟩
        change (S • (S⁻¹ • z)).re = z.re
        rw [smul_inv_smul]
    _ = _ := finiteOrigin_finite_ideal_chord_abscissas (S • u) q hq hEnds.1

/-- The actual ordinary edge joining a cubic and a labelled folded leaf
has the two exact half-open windows ending at the two copies of its
original cusp pole. At any finite point those copies preserve height. -/
theorem actual_finite_mixed_dual_edge_root_abscissa_windows (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hV : (vertexAngles (.inl t.val) v).isSome) (hW : IsLeaf (.inl t.val) w)
    (hAdj : AdjacentSides (.inl t.val) v j w k ∨ AdjacentSides (.inl t.val) w k v j)
    (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let p := finiteOriginKleinTileCorner t R (w,d) 2
    ∃ (u : ℍ) (δ σ : Δ),
      finiteOriginKleinDualCenter t R (v,d) = klein u ∧
      let S := P⁻¹*(δ:SL(2,ℝ))
      let T := inFrame P (σ:SL(2,ℝ))*S
      let q (A : SL(2,ℝ)) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) p
      let r (A : SL(2,ℝ)) := (q A).re/(1-(q A).im)
      let E := klein ⁻¹' segment ℝ (klein u) p
      (∀ A ∈ ({S,T}:Set SL(2,ℝ)),
        q A ≠ Complex.I ∧ (A • u).re ≠ r A ∧
        (fun z : ℍ => (A • z).re) '' E =
          {x | ∃ θ ∈ Ico (0:ℝ) 1, x = (1-θ)*(A • u).re+θ*r A}) ∧
      ∀ z ∈ E, (S • z).im = (T • z).im ∧ ∀ n : ℤ, (T • z).re ≠ (S • z).re+(n:ℝ) := by
  intro Δ P p
  let a := finiteOriginKleinDualCenter t R (v,d)
  let b := finiteOriginKleinDualCenter t R (w,d)
  cases hv : vertexAngles (.inl t.val) v with
  | none => simp [hv] at hV
  | some ab =>
    have hCv := (actual_finite_atlas_plane_eq_dual_support t R (v,d)).2.2
    simp only [hv] at hCv
    obtain ⟨y,_,_,hy⟩ := hCv
    let u := ((d:SL(2,ℝ))*finiteOriginKleinChart t R v) • y
    have hu : a = klein u := hy
    have hw : vertexAngles (.inl t.val) w = none := hW
    have hb := (actual_finite_atlas_plane_eq_dual_support t R (w,d)).2.2
    simp only [hw] at hb
    have hp : ‖p‖ = 1 := finiteOriginKleinTileCorner_norm t R (w,d) 2
    have hArc : ∃ δ σ : Δ, ∀ z : ℍ, klein z ∈ segment ℝ (klein u) p →
        let x := (P⁻¹*(δ:SL(2,ℝ))) • z
        let N := inFrame P (σ:SL(2,ℝ))
        x ∈ frontier (originHeightCell Δ P) ∧
          N • x ∈ frontier (originHeightCell Δ P) ∧ (N • x).im = x.im ∧
          ∀ n : ℤ, (N • x).re ≠ x.re+(n:ℝ) := by
      rcases hAdj with h | h
      · obtain ⟨δ,σ,_,hRed⟩ := actual_finite_ordinary_seam_root_red_arcs t R hN v w j k h d
        refine ⟨δ,σ,fun z hz => ?_⟩
        have hz' : klein z ∈ segment ℝ a b := by rwa [hu,show b = p from hb]
        exact ⟨(hRed z hz').1,(hRed z hz').2.2⟩
      · obtain ⟨δ,σ,_,hRed⟩ := actual_finite_ordinary_seam_root_red_arcs t R hN w v k j h d
        refine ⟨δ,σ,fun z hz => ?_⟩
        have hz' : klein z ∈ segment ℝ b a := by rwa [hu,show b = p from hb,segment_symm]
        exact ⟨(hRed z hz').1,(hRed z hz').2.2⟩
    obtain ⟨δ,σ,hRed⟩ := hArc
    let S := P⁻¹*(δ:SL(2,ℝ))
    let N := inFrame P (σ:SL(2,ℝ))
    let T := N*S
    refine ⟨u,δ,σ,hu,?_,?_⟩
    · intro A hA
      apply finiteOrigin_root_red_ray_abscissas_under_frame t R u p hp A
      rcases hA with hS | hT
      · subst A
        exact fun z hz => (hRed z hz).1
      · have hT' : A = T := hT
        rw [hT']
        intro z hz
        change (N*S) • z ∈ _
        rw [mul_smul]
        exact (hRed z hz).2.1
    · intro z hz
      change (S • z).im = ((N*S) • z).im ∧ ∀ n : ℤ, ((N*S) • z).re ≠ (S • z).re+(n:ℝ)
      rw [show (N*S) • z = N • (S • z) from mul_smul N S z]
      exact ⟨(hRed z hz).2.2.1.symm,(hRed z hz).2.2.2⟩

end WP.V5.Brownian.BC
