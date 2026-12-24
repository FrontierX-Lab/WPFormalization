import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.InteriorCharts
import Papers.WP.Proof.Geometry.FiniteTriangleSLNormalization

/-! An identification of the same open subsurface by its local isometries
preserves the genuine intrinsic metric. The argument transports a minimizing
projected geodesic and uses its local length bounds on the whole interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups
universe u v

namespace WP.V5.Stage1.IntrinsicCompletion

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet

private theorem interval_end_dist_le_of_local {Y : Type*} [MetricSpace Y]
    (f : unitInterval → Y) (hf : Continuous f) (C : ℝ)
    (hLoc : ∀ t : unitInterval, ∃ ε > 0, ∀ s : unitInterval, dist s t < ε →
      dist (f s) (f t) ≤ C * |(s : ℝ)-(t : ℝ)|) :
    dist (f 0) (f 1) ≤ C := by
  let S := {t : unitInterval | dist (f 0) (f t) ≤ C*(t:ℝ)}
  have hClosed : IsClosed S := isClosed_le (continuous_const.dist hf)
    (continuous_const.mul continuous_subtype_val)
  have hS : IsCompact S := hClosed.isCompact
  have h0 : (0:unitInterval) ∈ S := by simp [S]
  obtain ⟨r,hr,hMax⟩ := hS.exists_isMaxOn ⟨0,h0⟩
    (continuous_subtype_val : Continuous ((↑) : unitInterval → ℝ)).continuousOn
  have hr1 : (r:ℝ)=1 := by
    refine le_antisymm r.property.2 (le_of_not_gt ?_)
    intro hlt
    obtain ⟨ε,hε,hNear⟩ := hLoc r
    let e := min (ε/2) ((1-(r:ℝ))/2)
    have he : 0 < e := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt))
    let s : unitInterval := ⟨(r:ℝ)+e,⟨by linarith only [r.property.1,he],by
      have hh : e ≤ (1-(r:ℝ))/2 := min_le_right _ _
      linarith only [hh,hlt]⟩⟩
    have hDist : dist s r = e := by
      change dist ((r:ℝ)+e) (r:ℝ) = _
      rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos he]
    have he' : e < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hNear' := hNear s (hDist.symm ▸ he')
    rw [←Real.dist_eq,show dist (s:ℝ) (r:ℝ) = e from hDist] at hNear'
    have hs : s ∈ S := by
      change dist (f 0) (f s) ≤ C*((r:ℝ)+e)
      rw [mul_add]
      calc
        _ ≤ dist (f 0) (f r) + dist (f r) (f s) := dist_triangle _ _ _
        _ ≤ _ := add_le_add hr (by rwa [dist_comm])
    have hle : (r:ℝ)+e ≤ r := hMax hs
    linarith only [hle,he]
  have heq : r=1 := Subtype.ext hr1
  change dist (f 0) (f r) ≤ C * (r:ℝ) at hr
  simpa only [heq,show ((1:unitInterval):ℝ)=1 from rfl,mul_one] using hr

private theorem affine_geodesic_between_interiors (C : Set ℍ) (hC : GeodesicallyConvex C)
    {x y : ℍ} (hx : x ∈ interior C) (hy : y ∈ interior C) :
    ∃ γ : unitInterval → ℍ, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ interior C) ∧
      ∀ s t, dist (γ s) (γ t) = dist s t * dist x y := by
  obtain ⟨P,hPx,hPy⟩ := canonical_exists_pair_vertical x y
  let a := Real.log (P • x).im
  let b := Real.log (P • y).im
  let g := conjugateAxis P⁻¹
  have ha : g a = x := by
    change P⁻¹ • axis a = x
    have he : axis a = P • x := UpperHalfPlane.ext_re_im hPx.symm (Real.exp_log (P • x).im_pos)
    rw [he,inv_smul_smul]
  have hb : g b = y := by
    change P⁻¹ • axis b = y
    have he : axis b = P • y := UpperHalfPlane.ext_re_im hPy.symm (Real.exp_log (P • y).im_pos)
    rw [he,inv_smul_smul]
  have hG : Isometry g := isometry_conjugateAxis P⁻¹
  let γ (t : unitInterval) := g (a+(t:ℝ)*(b-a))
  refine ⟨γ,by simpa only [γ,show ((0:unitInterval):ℝ)=0 from rfl,zero_mul,add_zero] using ha,
    by simpa only [γ,show ((1:unitInterval):ℝ)=1 from rfl,one_mul,add_sub_cancel] using hb,?_,?_⟩
  · intro t
    apply actual_geodesicallyConvex_interior C hC g hG a b (ha.symm ▸ hx) (hb.symm ▸ hy)
    rw [←segment_eq_uIcc]
    have hEq : a + (t:ℝ)*(b-a) = AffineMap.lineMap a b (t:ℝ) := by
      rw [AffineMap.lineMap_apply_ring]
      ring
    rw [hEq]
    exact lineMap_mem_segment ℝ a b t.property
  · intro s t
    change dist (g (a+(s:ℝ)*(b-a))) (g (a+(t:ℝ)*(b-a))) =
      dist (s:ℝ) (t:ℝ) * dist x y
    rw [←ha,←hb,hG.dist_eq,hG.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_comm a b]
    rw [show a+(s:ℝ)*(b-a)-(a+(t:ℝ)*(b-a))=((s:ℝ)-(t:ℝ))*(b-a) by ring,abs_mul]

variable {B : BorderedGeometry.{u,v}} (P Q : IntrinsicPiece B)

theorem interior_equiv_nonexpanding
    (e : intrinsicInterior P.model ≃ₜ intrinsicInterior Q.model)
    (hE : ∀ p : intrinsicInterior P.model, Q.point (e p).val = P.point p.val)
    (x y : intrinsicInterior P.model) :
    dist (e x) (e y) ≤ dist x y := by
  let S := P.model.surface
  obtain ⟨x₀,hx₀,hx⟩ := x.property
  obtain ⟨y₀,hy₀,hy⟩ := y.property
  have hXd := interior_subset hx₀
  have hYd := interior_subset hy₀
  obtain ⟨g,hG⟩ := quotient_dist_attained S hXd hYd
  have hyG := quotient_interior_invariant S g hy₀
  have hproj : S.project (g.val y₀) = y.val := by
    have he := (S.fibers y₀ hYd (g.val y₀) (interior_subset hyG)).mpr ⟨g,rfl⟩
    exact he.symm.trans hy
  obtain ⟨γ,hγ0,hγ1,hγI,hγDist⟩ :=
    affine_geodesic_between_interiors S.domain S.domain_convex hx₀ hyG
  have hγD (t : unitInterval) : γ t ∈ S.domain := interior_subset (hγI t)
  let p (t : unitInterval) : intrinsicInterior P.model :=
    ⟨S.project (γ t),⟨γ t,hγI t,rfl⟩⟩
  let q (t : unitInterval) := e (p t)
  let D := dist x y
  have hD : dist x₀ (g.val y₀)=D := by
    change dist x₀ (g.val y₀) = dist x.val y.val
    rw [←hG,hx,hy]
  have hDge (s t : unitInterval) : dist (p s) (p t) ≤ dist s t * D := by
    change dist (S.project (γ s)) (S.project (γ t)) ≤ _
    exact (quotient_project_dist_le S (hγD s) (hγD t)).trans
      (by rw [hγDist,hD])
  have hcont : Continuous p := by
    have hLip : LipschitzWith (Real.toNNReal D) p := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro s t
      rw [Real.coe_toNNReal _ (show 0 ≤ D from dist_nonneg),mul_comm]
      exact hDge s t
    exact hLip.continuous
  have hqcont : Continuous q := e.continuous.comp hcont
  have hLocal (t : unitInterval) : ∃ ε>0, ∀ s : unitInterval, dist s t < ε →
      dist (q s) (q t) ≤ D*|(s:ℝ)-(t:ℝ)| := by
    obtain ⟨r,hr,hP⟩ := P.local_isometry (p t).val
    obtain ⟨r',hr',hQ⟩ := Q.local_isometry (q t).val
    let W := (fun s => (p s).val) ⁻¹' ball (p t).val r ∩
      (fun s => (q s).val) ⁻¹' ball (q t).val r'
    have hW : IsOpen W := (isOpen_ball.preimage (continuous_subtype_val.comp hcont)).inter
      (isOpen_ball.preimage (continuous_subtype_val.comp hqcont))
    have htW : t∈W := ⟨mem_ball_self hr, mem_ball_self hr'⟩
    obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hW t htW
    refine ⟨ε,hε,fun s hs => ?_⟩
    have hWs : s∈W := hB hs
    change dist (q s).val (q t).val ≤ _
    calc
      _ = dist (Q.point (q s).val) (Q.point (q t).val) :=
        (hQ _ hWs.2 _ (mem_ball_self hr')).symm
      _ = dist (P.point (p s).val) (P.point (p t).val) := by simp only [q,hE]
      _ = dist (p s).val (p t).val := hP _ hWs.1 _ (mem_ball_self hr)
      _ ≤ _ := by
        have hb := hDge s t
        change dist (p s).val (p t).val ≤ dist (s:ℝ) (t:ℝ) * D at hb
        rw [Real.dist_eq,mul_comm] at hb
        exact hb
  have h0 : p 0=x := by
    apply Subtype.ext
    change S.project (γ 0)=x.val
    rw [hγ0,hx]
  have h1 : p 1=y := by
    apply Subtype.ext
    change S.project (γ 1)=y.val
    rw [hγ1,hproj]
  have h := interval_end_dist_le_of_local q hqcont D hLocal
  simpa only [q,h0,h1] using h

theorem interior_equiv_isometry (e : intrinsicInterior P.model ≃ₜ intrinsicInterior Q.model)
    (hE : ∀ p : intrinsicInterior P.model, Q.point (e p).val = P.point p.val) :
    Isometry e := Isometry.of_dist_eq fun x y => by
  refine le_antisymm (interior_equiv_nonexpanding P Q e hE x y) ?_
  have hInv (q : intrinsicInterior Q.model) : P.point (e.symm q).val = Q.point q.val := by
    simpa only [e.apply_symm_apply] using (hE (e.symm q)).symm
  simpa only [e.symm_apply_apply] using interior_equiv_nonexpanding Q P e.symm hInv (e x) (e y)

end WP.V5.Stage1.IntrinsicCompletion
