import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalTriangleArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicOpenEdgeSites

/-! Interior-disjoint, locally finite physical ideal triangles covering the
open disk have an opposite triangle along each original side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

private theorem continuous_actual_orientation (a b : ℂ) : Continuous (orient a b) := by
  unfold orient cross
  fun_prop

private theorem ideal_triangle_chord_sign_nonneg (a b c q : ℂ) (h : 0 < orient a b c)
    (hq : q ∈ convexHull ℝ ({a,b,c} : Set ℂ)) : 0 ≤ orient a b q := by
  apply convexHull_orient_nonneg a b _ _ q hq
  rintro _ (rfl | rfl | rfl) <;> simp [h.le]

private theorem ideal_triangle_interior_nonempty (a b c : ℂ) (h : 0 < orient a b c) :
    (interior (convexHull ℝ ({a,b,c} : Set ℂ))).Nonempty := by
  let q := (1/3 : ℝ) • a + (1/3 : ℝ) • b + (1/3 : ℝ) • c
  refine ⟨q,(ideal_triangle_interior_iff_chord_signs _ _ _ _ h).mpr ?_⟩
  have h₁ : orient a b q = (1/3) * orient a b c := by
    simp only [q,orient,cross,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have h₂ : orient b c q = (1/3) * orient a b c := by
    simp only [q,orient,cross,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have h₃ : orient c a q = (1/3) * orient a b c := by
    simp only [q,orient,cross,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [h₁,h₂,h₃]
  exact ⟨by positivity,by positivity,by positivity⟩

private theorem opposite_hull_on_other_half (a b c : ℂ) (h : 0 < orient a b c) (aNe : a ≠ b)
    (m : ℂ) (hm : m ∈ openSegment ℝ a b) (U : Set ℂ) (hConv : Convex ℝ U) (hmU : m ∈ U)
    (hIn : (interior U).Nonempty)
    (hDis : Disjoint (interior (convexHull ℝ ({a,b,c} : Set ℂ))) (interior U)) :
    ∀ z ∈ U, orient a b z ≤ 0 := by
  intro x hx
  by_contra! hX
  let D := U ∩ {u | 0 ≤ orient a b u}
  have hDC : Convex ℝ D := hConv.inter (convex_orient_nonneg a b)
  have hSide : IsOpen {u | 0 < orient a b u} :=
    isOpen_lt continuous_const (continuous_actual_orientation a b)
  have hxCl : x ∈ closure (interior U) := by
    rw [hConv.closure_interior_eq_closure_of_nonempty_interior hIn]
    exact subset_closure hx
  obtain ⟨y,hyP,hyU⟩ := mem_closure_iff_nhds.mp hxCl _ (hSide.mem_nhds hX)
  have hDIn : (interior D).Nonempty := by
    refine ⟨y,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact inter_mem (mem_interior_iff_mem_nhds.mp hyU)
      (Filter.mem_of_superset (hSide.mem_nhds hyP) fun u hq => by
        change 0 ≤ orient a b u
        exact le_of_lt (show 0 < orient a b u from hq))
  obtain ⟨r,s,hr,hs,hrs,hmEq⟩ := hm
  have hmLine : orient a b m = 0 := by
    rw [←hmEq,orient_combo _ _ _ _ _ _ hrs,orient_self_left,orient_self_right,mul_zero,mul_zero,
      add_zero]
  have hmBC : 0 < orient b c m := by
    rw [←hmEq,orient_combo _ _ _ _ _ _ hrs,orient_self_left,mul_zero,add_zero]
    exact mul_pos hr ((orient_cyclic a b c) ▸ h)
  have hmCA : 0 < orient c a m := by
    rw [←hmEq,orient_combo _ _ _ _ _ _ hrs,orient_self_right,mul_zero,zero_add]
    exact mul_pos hs ((orient_cyclic c a b).symm ▸ h)
  have hmD : m ∈ closure (interior D) := by
    rw [hDC.closure_interior_eq_closure_of_nonempty_interior hDIn]
    exact subset_closure ⟨hmU,hmLine.ge⟩
  let W := {u | 0 < orient b c u} ∩ {u | 0 < orient c a u}
  have hW : IsOpen W := (isOpen_lt continuous_const (continuous_actual_orientation b c)).inter
    (isOpen_lt continuous_const (continuous_actual_orientation c a))
  obtain ⟨z,⟨hzBC,hzCA⟩,hzD⟩ := mem_closure_iff_nhds.mp hmD W (hW.mem_nhds ⟨hmBC,hmCA⟩)
  have hzAB := interior_orient_pos a b z aNe (interior_mono inter_subset_right hzD)
  exact Set.disjoint_left.mp hDis
    ((ideal_triangle_interior_iff_chord_signs _ _ _ _ h).mpr ⟨hzAB,hzBC,hzCA⟩)
    (interior_mono inter_subset_left hzD)

private theorem opposite_triangle_reorder (a b x y z m : ℂ) (hab : a ≠ b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hXYZ : 0 < orient x y z) (hZero : orient a b m = 0) (hm : m ∈ openSegment ℝ x y)
    (hHalf : ∀ u ∈ convexHull ℝ ({x,y,z} : Set ℂ), orient a b u ≤ 0) :
    ∃ d : ℂ, convexHull ℝ ({x,y,z} : Set ℂ) = convexHull ℝ ({b,a,d} : Set ℂ) ∧
      0 < orient b a d := by
  obtain ⟨r,s,hr,hs,hrs,hmEq⟩ := hm
  have hX := hHalf x (subset_convexHull ℝ _ (Or.inl rfl))
  have hY := hHalf y (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
  have hmEq' := (orient_combo a b x y r s hrs)
  rw [hmEq,hZero] at hmEq'
  have hxZ : orient a b x = 0 := by nlinarith only [hX,hY,hr,hs,hmEq']
  have hyZ : orient a b y = 0 := by nlinarith only [hX,hY,hr,hs,hmEq']
  have hZ := hHalf z (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
  have hZ' : 0 < orient b a z := by
    rw [orient_reverse]
    apply neg_pos.mpr
    rcases originKlein_ideal_point_on_line ha hb hx hab hxZ with rfl | rfl <;>
      rcases originKlein_ideal_point_on_line ha hb hy hab hyZ with rfl | rfl
    · simp [orient] at hXYZ
    · exact lt_of_le_of_ne hZ hXYZ.ne'
    · rw [orient_reverse] at hXYZ
      exact neg_pos.mp hXYZ
    · simp [orient] at hXYZ
  refine ⟨z,?_,hZ'⟩
  rcases originKlein_ideal_point_on_line ha hb hx hab hxZ with rfl | rfl <;>
    rcases originKlein_ideal_point_on_line ha hb hy hab hyZ with rfl | rfl
  · simp [orient] at hXYZ
  · congr 1
    ext u
    simp [or_left_comm]
  · rfl
  · simp [orient] at hXYZ

set_option maxHeartbeats 1700000 in
-- A fixed compact disk leaves finitely many possible neighboring triangles at the physical midpoint.
/-- Every oriented side of a locally finite ideal triangulation of the
actual open Klein disk has an opposite physical triangle. -/
theorem physical_ideal_triangle_side_has_opposite {ι : Type*}
    (T : ι → Set ℂ) (v : ι → Fin 3 → ℂ)
    (hT : ∀ j, T j = convexHull ℝ ({v j 0,v j 1,v j 2} : Set ℂ))
    (hNorm : ∀ j k, ‖v j k‖ = 1) (hPos : ∀ j, 0 < orient (v j 0) (v j 1) (v j 2))
    (hCover : ball (0 : ℂ) 1 ⊆ ⋃ j, T j)
    (hDis : Pairwise (fun j k => Disjoint (interior (T j)) (interior (T k))))
    (hFinite : ∀ K : Set ℂ, IsCompact K → K ⊆ ball (0 : ℂ) 1 →
      {j : ι | (T j ∩ K).Nonempty}.Finite)
    (j : ι) (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hABC : 0 < orient a b c)
    (hj : T j = convexHull ℝ ({a,b,c} : Set ℂ)) :
    ∃ k d, T k = convexHull ℝ ({b,a,d} : Set ℂ) ∧ 0 < orient b a d := by
  classical
  have hab : a ≠ b := by
    intro he
    rw [he] at hABC
    simp [orient] at hABC
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let m := midpoint ℝ a b
  have hm : m ∈ openSegment ℝ a b := midpoint_mem_openSegment (𝕜 := ℝ) a b
  have hmB : m ∈ ball (0 : ℂ) 1 := by
    simpa only [interior_closedBall'] using (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
      (by simpa using ha.le) (by simpa using hb.le) hab hm
  have hmNorm : ‖m‖ < 1 := by simpa using hmB
  have hmZero : orient a b m = 0 := by
    obtain ⟨r,s,hr,hs,hrs,he⟩ := hm
    rw [←he,orient_combo _ _ _ _ _ _ hrs,orient_self_left,orient_self_right,mul_zero,mul_zero,
      add_zero]
  let R := (1 - ‖m‖) / 2
  let K := closedBall m R
  have hK : K ⊆ ball (0 : ℂ) 1 := by
    intro u hu
    have h := dist_triangle u m 0
    have huR := mem_closedBall.mp hu
    simp only [dist_zero_right] at h
    rw [mem_ball,dist_zero_right]
    dsimp only [R] at huR
    linarith only [h,huR,hmNorm]
  let E := {k : ι // (T k ∩ K).Nonempty}
  let _ : Finite E := (hFinite K (isCompact_closedBall _ _) hK).to_subtype
  let W (k : E) := if m ∈ T k then univ else (T k)ᶜ
  let V := ball m R ∩ ⋂ k : E, W k
  have hVOpen : IsOpen V := isOpen_ball.inter (isOpen_iInter_of_finite fun k => by
    dsimp only [W]
    split_ifs
    · exact isOpen_univ
    · rw [hT]
      have hF := (Set.toFinite ({v k 0,v k 1,v k 2} : Set ℂ)).isCompact_convexHull ℝ
      exact hF.isClosed.isOpen_compl)
  have hmV : m ∈ V := by
    refine ⟨mem_ball_self (by dsimp [R]; linarith only [hmNorm]),mem_iInter.mpr fun k => ?_⟩
    by_cases he : m ∈ T k <;> simp [W,he]
  have hEx : ∃ q ∈ V, orient a b q < 0 := by
    by_contra! hNo
    have hIn : m ∈ interior {u | 0 ≤ orient a b u} :=
      interior_mono (fun u hu => hNo u hu) (hVOpen.interior_eq.symm ▸ hmV)
    exact (interior_orient_pos a b m hab hIn).ne' hmZero
  obtain ⟨q,hq,hqNeg⟩ := hEx
  have hqK : q ∈ K := ball_subset_closedBall hq.1
  obtain ⟨k,hqT⟩ := mem_iUnion.mp (hCover (hK hqK))
  have hjk : j ≠ k := by
    intro he
    rw [←he,hj] at hqT
    exact hqNeg.not_ge (ideal_triangle_chord_sign_nonneg a b c q hABC hqT)
  let e : E := ⟨k,q,hqT,hqK⟩
  have hmT : m ∈ T k := by
    by_contra hNot
    have hW := mem_iInter.mp hq.2 e
    simp only [W,show ¬ m ∈ T e from hNot,ite_false,mem_compl_iff] at hW
    exact hW hqT
  let x := v k 0
  let y := v k 1
  let z := v k 2
  have hXYZ : 0 < orient x y z := hPos k
  have hU := hT k
  rw [hU] at hmT
  have hHalf : ∀ u ∈ convexHull ℝ ({x,y,z} : Set ℂ), orient a b u ≤ 0 := by
    apply opposite_hull_on_other_half a b c hABC hab m hm _ (convex_convexHull _ _) hmT
      (ideal_triangle_interior_nonempty x y z hXYZ)
    simpa only [hj,hU] using hDis hjk
  have hmI : m ∉ interior (convexHull ℝ ({x,y,z} : Set ℂ)) := by
    intro he
    have hStrict := interior_orient_pos b a m hab.symm (interior_mono (show
      convexHull ℝ ({x,y,z} : Set ℂ) ⊆ {u | 0 ≤ orient b a u} from fun u hu => by
        rw [mem_ofPred_eq,orient_reverse]; exact neg_nonneg.mpr (hHalf u hu)) he)
    rw [orient_reverse,hmZero,neg_zero] at hStrict
    exact (lt_irrefl _ hStrict)
  have hRotate (u v w : ℂ) : ({u,v,w} : Set ℂ) = {v,w,u} := by
    ext p
    simp [or_comm,or_left_comm]
  have hPick (u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hP : 0 < orient u v w)
      (hEq : T k = convexHull ℝ ({u,v,w} : Set ℂ)) (hZero : orient u v m = 0) :
      ∃ d, T k = convexHull ℝ ({b,a,d} : Set ℂ) ∧ 0 < orient b a d := by
    have he : convexHull ℝ ({x,y,z} : Set ℂ) = convexHull ℝ ({u,v,w} : Set ℂ) := hU.symm.trans hEq
    have hmS := actual_ideal_triangle_side_in_open_chord u v w m hu hv hmNorm hP (he ▸ hmT) hZero
    obtain ⟨d,hd,hSign⟩ := opposite_triangle_reorder a b u v w m hab ha hb hu hv hP hmZero hmS
      (by rw [←he]; exact hHalf)
    exact ⟨d,hEq.trans hd,hSign⟩
  suffices hg : orient x y m = 0 ∨ orient y z m = 0 ∨ orient z x m = 0 by
    obtain he | he | he := hg
    · exact ⟨k,hPick x y z (hNorm k 0) (hNorm k 1) hXYZ hU he⟩
    · exact ⟨k,hPick y z x (hNorm k 1) (hNorm k 2) ((orient_cyclic x y z) ▸ hXYZ)
        (hU.trans (congrArg (convexHull ℝ) (hRotate x y z))) he⟩
    · exact ⟨k,hPick z x y (hNorm k 2) (hNorm k 0) ((orient_cyclic z x y).symm ▸ hXYZ)
        (hU.trans (congrArg (convexHull ℝ) ((hRotate x y z).trans (hRotate y z x)))) he⟩
  by_contra! hAll
  have h₁ := ideal_triangle_chord_sign_nonneg x y z m hXYZ hmT
  have h₂ := ideal_triangle_chord_sign_nonneg y z x m ((orient_cyclic x y z) ▸ hXYZ)
    ((hRotate x y z) ▸ hmT)
  have h₃ := ideal_triangle_chord_sign_nonneg z x y m ((orient_cyclic z x y).symm ▸ hXYZ)
    (((hRotate x y z).trans (hRotate y z x)) ▸ hmT)
  exact hmI ((ideal_triangle_interior_iff_chord_signs _ _ _ _ hXYZ).mpr
    ⟨lt_of_le_of_ne h₁ hAll.1.symm,lt_of_le_of_ne h₂ hAll.2.1.symm,lt_of_le_of_ne h₃ hAll.2.2.symm⟩)

private theorem ideal_triangle_contact_side (x y z q : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hq : ‖q‖ < 1) (hPos : 0 < orient x y z)
    (hIn : q ∈ convexHull ℝ ({x,y,z} : Set ℂ)) (hNot : q ∉ interior (convexHull ℝ {x,y,z})) :
    ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ 0 < orient a b c ∧ q ∈ openSegment ℝ a b ∧
      convexHull ℝ ({x,y,z} : Set ℂ) = convexHull ℝ ({a,b,c} : Set ℂ) := by
  have hRotate (a b c : ℂ) : ({a,b,c} : Set ℂ) = {b,c,a} := by
    ext u
    simp [or_comm,or_left_comm]
  have hRot₂ := (hRotate x y z).trans (hRotate y z x)
  have hYZX : 0 < orient y z x := (orient_cyclic x y z) ▸ hPos
  have hZXY : 0 < orient z x y := (orient_cyclic z x y).symm ▸ hPos
  have hIn₂ : q ∈ convexHull ℝ ({y,z,x} : Set ℂ) := (hRotate x y z) ▸ hIn
  have hIn₃ : q ∈ convexHull ℝ ({z,x,y} : Set ℂ) := hRot₂ ▸ hIn
  suffices he : orient x y q = 0 ∨ orient y z q = 0 ∨ orient z x q = 0 by
    rcases he with he | he | he
    · exact ⟨x,y,z,hx,hy,hPos,actual_ideal_triangle_side_in_open_chord x y z q hx hy hq
        hPos hIn he,rfl⟩
    · exact ⟨y,z,x,hy,hz,hYZX,actual_ideal_triangle_side_in_open_chord y z x q hy hz hq
        hYZX hIn₂ he,congrArg (convexHull ℝ) (hRotate x y z)⟩
    · exact ⟨z,x,y,hz,hx,hZXY,actual_ideal_triangle_side_in_open_chord z x y q hz hx hq
        hZXY hIn₃ he,congrArg (convexHull ℝ) hRot₂⟩
  by_contra! he
  refine hNot ((ideal_triangle_interior_iff_chord_signs _ _ _ _ hPos).mpr ⟨?_,?_,?_⟩)
  · exact lt_of_le_of_ne (ideal_triangle_chord_sign_nonneg x y z q hPos hIn) he.1.symm
  · exact lt_of_le_of_ne (ideal_triangle_chord_sign_nonneg y z x q hYZX hIn₂) he.2.1.symm
  · exact lt_of_le_of_ne (ideal_triangle_chord_sign_nonneg z x y q hZXY hIn₃) he.2.2.symm

/-- Distinct physical triangle interiors that are disjoint can meet at an
actual finite point only along a whole common oriented side. -/
theorem physical_ideal_triangle_contact_is_paired_side (x y z x' y' z' q : ℂ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hx' : ‖x'‖ = 1) (hy' : ‖y'‖ = 1) (hz' : ‖z'‖ = 1)
    (hPos : 0 < orient x y z) (hPos' : 0 < orient x' y' z') (hq : ‖q‖ < 1)
    (hX : q ∈ convexHull ℝ ({x,y,z} : Set ℂ)) (hY : q ∈ convexHull ℝ ({x',y',z'} : Set ℂ))
    (hDis : Disjoint (interior (convexHull ℝ ({x,y,z} : Set ℂ)))
      (interior (convexHull ℝ ({x',y',z'} : Set ℂ)))) :
    ∃ a b c d : ℂ, 0 < orient a b c ∧ 0 < orient b a d ∧ q ∈ openSegment ℝ a b ∧
      convexHull ℝ ({x,y,z} : Set ℂ) = convexHull ℝ ({a,b,c} : Set ℂ) ∧
      convexHull ℝ ({x',y',z'} : Set ℂ) = convexHull ℝ ({b,a,d} : Set ℂ) := by
  let X := convexHull ℝ ({x,y,z} : Set ℂ)
  let Y := convexHull ℝ ({x',y',z'} : Set ℂ)
  have hXI : (interior X).Nonempty := ideal_triangle_interior_nonempty x y z hPos
  have hYI : (interior Y).Nonempty := ideal_triangle_interior_nonempty x' y' z' hPos'
  have hClX : q ∈ closure (interior X) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hXI]
    exact subset_closure hX
  have hClY : q ∈ closure (interior Y) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hYI]
    exact subset_closure hY
  have hNoX : q ∉ interior X := by
    intro h
    obtain ⟨u,hu,hv⟩ := mem_closure_iff_nhds.mp hClY _ (isOpen_interior.mem_nhds h)
    exact Set.disjoint_left.mp hDis hu hv
  have hNoY : q ∉ interior Y := by
    intro h
    obtain ⟨u,hu,hv⟩ := mem_closure_iff_nhds.mp hClX _ (isOpen_interior.mem_nhds h)
    exact Set.disjoint_left.mp hDis hv hu
  obtain ⟨a,b,c,ha,hb,hABC,hSeg,hTri⟩ := ideal_triangle_contact_side x y z q hx hy hz hq
    hPos hX hNoX
  obtain ⟨e,f,g,he,hf,hEFG,hSeg',hTri'⟩ := ideal_triangle_contact_side x' y' z' q hx' hy' hz' hq
    hPos' hY hNoY
  have hab : a ≠ b := by
    intro h
    rw [h] at hABC
    simp [orient] at hABC
  have hLine : orient a b q = 0 := by
    obtain ⟨r,s,_,_,hrs,hrsq⟩ := hSeg
    rw [←hrsq,orient_combo _ _ _ _ _ _ hrs,orient_self_left,orient_self_right,mul_zero,mul_zero,
      add_zero]
  have hHalf : ∀ u ∈ convexHull ℝ ({e,f,g} : Set ℂ), orient a b u ≤ 0 := by
    rw [←hTri']
    apply opposite_hull_on_other_half a b c hABC hab q hSeg Y (convex_convexHull _ _) hY hYI
    rw [←hTri]
    exact hDis
  obtain ⟨d,hd,hBAD⟩ := opposite_triangle_reorder a b e f g q hab ha hb he hf hEFG hLine hSeg' hHalf
  exact ⟨a,b,c,d,hABC,hBAD,hSeg,hTri,hTri'.trans hd⟩

end WP.V5.Brownian.BC
