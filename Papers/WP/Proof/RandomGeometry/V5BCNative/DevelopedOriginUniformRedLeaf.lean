import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginNearestLeafDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedContinuity

/-! The actual clipped contour estimate extends to every point of its
closed red graph, including the endpoints of the open visits. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped MatrixGroups UpperHalfPlane unitInterval Topology

namespace WP.V5.Brownian.BC

open Common FirstCut CyclicReroot WP.V5.Brownian.BC.Geometry WP.V5.Brownian
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicMargulis

private theorem original_closed_clock_window (x : ℕ → ℝ) (hStrict : StrictMono x)
    (D : ℕ) (hD : 0 < D) (hZero : x 0 = 0) (hOne : x D = 1)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ∃ i : Fin D, r ∈ Icc (x i.val) (x (i.val+1)) := by
  by_cases hEnd : r = 1
  · have hEq : D-1+1 = D := by omega
    refine ⟨⟨D-1,by omega⟩,?_⟩
    change r ∈ Icc (x (D-1)) (x (D-1+1))
    rw [←hEnd] at hOne
    rw [hEq,←hOne]
    exact ⟨hStrict.monotone (by omega),le_rfl⟩
  · have hFind : ∃ k : ℕ, r < x k := ⟨D,hOne.symm ▸ lt_of_le_of_ne hr.2 hEnd⟩
    let k := Nat.find hFind
    have hk : r < x k := Nat.find_spec hFind
    have hkD : k ≤ D := Nat.find_min' hFind (hOne.symm ▸ lt_of_le_of_ne hr.2 hEnd)
    have hkPos : 0 < k := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,hZero] at hk
      exact (not_lt_of_ge hr.1) hk
    let i : Fin D := ⟨k-1,by omega⟩
    have hi : i.val+1 = k := by dsimp only [i]; omega
    have hiL : x i.val ≤ r := le_of_not_gt (Nat.find_min hFind (by dsimp only [i,k]; omega))
    exact ⟨i,hiL,(hi.symm ▸ hk).le⟩

private theorem approach_closed_window_point (b : ℍ) (H : ℝ → ℝ) (hH : Continuous H)
    (hB : b.im = H b.re) (l r : ℝ) (hlr : l < r) (hRe : b.re ∈ Icc l r)
    (hPos : ∀ x ∈ Ioo l r, 0 < H x) :
    ∃ z : ℕ → ℍ, (∀ n, (z n).re ∈ Ioo l r ∧ (z n).im = H (z n).re) ∧
      Tendsto z atTop (𝓝 b) := by
  let a (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  let m := (l+r)/2
  let u (n : ℕ) := (1-a n)*b.re+a n*m
  have hm : m ∈ Ioo l r := ⟨by dsimp only [m]; linarith,by dsimp only [m]; linarith⟩
  have ha (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have ha₁ (n : ℕ) : a n ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hWin (n : ℕ) : u n ∈ Ioo l r := by
    have h₀ := mul_nonneg (sub_nonneg.mpr (ha₁ n)) (sub_nonneg.mpr hRe.1)
    have h₁ := mul_pos (ha n) (sub_pos.mpr hm.1)
    have h₂ := mul_nonneg (sub_nonneg.mpr (ha₁ n)) (sub_nonneg.mpr hRe.2)
    have h₃ := mul_pos (ha n) (sub_pos.mpr hm.2)
    dsimp only [u]
    exact ⟨by nlinarith only [h₀,h₁],by nlinarith only [h₂,h₃]⟩
  let z (n : ℕ) : ℍ := ⟨⟨u n,H (u n)⟩,hPos _ (hWin n)⟩
  refine ⟨z,fun n => ⟨hWin n,rfl⟩,?_⟩
  have hA : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hU : Tendsto u atTop (𝓝 b.re) := by
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub hA).mul_const b.re
    simpa only [sub_zero,one_mul,zero_mul,add_zero] using h.add (hA.mul_const m)
  have hIm : Tendsto (fun n => H (u n)) atTop (𝓝 b.im) := by
    rw [hB]
    exact hH.continuousAt.tendsto.comp hU
  have hReC := Complex.continuous_ofReal.continuousAt.tendsto.comp hU
  have hImC := Complex.continuous_ofReal.continuousAt.tendsto.comp hIm
  have he (w : ℍ) : (w.re:ℂ)+(w.im:ℂ)*Complex.I = (w:ℂ) := by
    apply Complex.ext <;> simp
  apply UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr
  change Tendsto (fun n => (z n:ℂ)) atTop (𝓝 (b:ℂ))
  have hZ : (fun n => ((u n:ℝ):ℂ)+((H (u n):ℝ):ℂ)*Complex.I) = (fun n => (z n:ℂ)) :=
    funext (fun n => he (z n))
  have h := hReC.add (hImC.mul (tendsto_const_nhds (x:=Complex.I)))
  change Tendsto (fun n : ℕ => (u n:ℂ)+(H (u n):ℂ)*Complex.I) atTop
    (𝓝 ((b.re:ℂ)+(b.im:ℂ)*Complex.I)) at h
  rwa [hZ,he b] at h

/-- Every point of the true one-period red graph is within its unit-cusp
depth plus the clipped contour error of some actual labelled leaf.
The estimate includes the closed finite-visit endpoints. -/
theorem finiteOrigin_closed_red_point_near_labelled_leaf
    (F : ClassicalFiniteGeometrySource) (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (hZero : f t none = 0)
    (ε : ℝ) (hε : 0 < ε)
    (hAngles : ∀ (v : Vertex (.inl t.val)) (ab : ℝ × ℝ), vertexAngles (.inl t.val) v = some ab →
      ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2)) (b : ℍ) (hb : b.re ∈ Icc (0:ℝ) 1) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    let H := originRedHeight R.cusps.lift.group P
    let D := (finiteContourOppositeVisits t.val).length
    let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
    letI : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group
    let E := (2*(maxExtremeBranchLength (decode t.val.1 t.val.2):ℝ)+6)*(2*Real.log (Real.pi/ε))+1
    b.im = H b.re → x D = 1 →
    (∀ i : Fin D, let q := finiteOppositeVisitAt t.val i
      ∃ (v w : Vertex (.inl t.val)) (δ : R.cusps.lift.group),
        v.val = tagParent q.1 ∧ w.val = some q.1 ∧
        AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0 ∧
        finiteOriginOpenVisitOccupied t R v w 1 δ (x i.val) (x (i.val+1))) →
    ∃ j : Fin (t.val.1.numLeaves+1),
      dist (π (P • b)) (π (finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t j))) ≤
        finiteOriginUnitCuspDepth F t (P • b)+E := by
  intro R P H D x π E hB hOne hVisit
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  have hD : 0 < D := finiteContourOppositeVisits_length_pos t.val
  have hInit : x 0 = 0 := by
    change finiteOriginIndexedVisitPhase f t 0 = 0
    rw [finiteOriginIndexedVisitPhase_initial,hZero]
  have hx : StrictMono x := strictMono_liftContourAbscissas _
  obtain ⟨i,hi⟩ := original_closed_clock_window x hx D hD hInit hOne b.re hb
  obtain ⟨v,w,δ,hV,hW,hSide,hOcc⟩ := hVisit i
  obtain ⟨g,hg,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have hPos (u : ℝ) (hu : u ∈ Ioo (x i.val) (x (i.val+1))) : 0 < H u := by
    obtain ⟨z,_,hFront,hRe⟩ := hOcc u hu
    let a := (P⁻¹*(δ:SL(2,ℝ))) • z
    change a ∈ frontier (originHeightCell Δ P) at hFront
    rw [frontier_originHeightCell_eq_red_graph Δ P g hg hForm] at hFront
    change a.im = H a.re at hFront
    change a.re = u at hRe
    rw [←hRe,←hFront]
    exact a.im_pos
  obtain ⟨bₙ,hbₙ,hLimit⟩ := approach_closed_window_point b H (continuous_finiteOriginRedBoundaryHeight t R)
    hB (x i.val) (x (i.val+1)) (hx (Nat.lt_succ_self i.val)) hi hPos
  have hDreal : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  let s : I := ⟨(i.val:ℝ)/D,div_nonneg (by positivity) hDreal.le,
    (div_le_one hDreal).mpr (Nat.cast_le.mpr i.isLt.le)⟩
  have hs : (D:ℝ)*(s:ℝ) = (i.val:ℝ) := by
    change (D:ℝ)*((i.val:ℝ)/D) = _
    field_simp [hDreal.ne']
  have hClock : (i.val:ℝ) ≤ (D:ℝ)*(s:ℝ) ∧ (D:ℝ)*(s:ℝ) ≤ ((i.val+1:ℕ):ℝ) := by
    rw [hs]
    exact ⟨le_rfl,Nat.cast_le.mpr (Nat.le_succ i.val)⟩
  let j := nearestLeafIndex (actualOppositeContourLeafTimes t.val.1.numLeaves t) s
  let a := π (finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t j))
  have Hbound (n : ℕ) : dist (π (P • bₙ n)) a ≤ finiteOriginUnitCuspDepth F t (P • bₙ n)+E := by
    have hh := finiteOrigin_red_foot_dist_nearest_original_leaf F t hN ε hε hAngles s i hClock
      (x i.val) (x (i.val+1)) v w δ hV hW hSide hOcc (bₙ n) (hbₙ n).1 (hbₙ n).2
    dsimp only [E]
    simpa only [add_assoc] using hh
  have hClose (n : ℕ) : dist (π (P • b)) a ≤
      finiteOriginUnitCuspDepth F t (P • b)+E+2*dist b (bₙ n) := by
    have hW := finiteOrigin_unit_cusp_depth_le_add_dist F t (P • b) (P • bₙ n)
    have hD := WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le Δ (P • b) (P • bₙ n)
    rw [(isometry_smul ℍ P).dist_eq] at hW hD
    linarith only [dist_triangle (π (P • b)) (π (P • bₙ n)) a,hD,hW,Hbound n]
  have hDlimit : Tendsto (fun n => dist b (bₙ n)) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds (x:=b)).dist hLimit
  have hL : Tendsto (fun n => finiteOriginUnitCuspDepth F t (P • b)+E+2*dist b (bₙ n)) atTop
      (𝓝 (finiteOriginUnitCuspDepth F t (P • b)+E)) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (hDlimit.const_mul 2)
  exact ⟨j,le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=dist (π (P • b)) a)) hL hClose⟩

end WP.V5.Brownian.BC
