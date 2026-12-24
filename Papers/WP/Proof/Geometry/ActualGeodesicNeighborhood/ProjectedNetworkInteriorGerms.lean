import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ProjectedNetworkDartRails
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualCleanKleinEdgeChart
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonLocalAssembly

/-! The two projected rails at a strict interior edge point give the
original ribbon separation and arbitrary-width local coverage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ}
variable {C : ActualNetworkVertexRails N R angle} (G : ActualNetworkEdgeRails C)
variable (ε : ℝ) (hε : 0 < ε)
variable (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
  ‖originalLiftedDartRail G d (s.val,r)‖ < 1)

omit [IsCancelSMul Γ ℍ] in
include hε in
private theorem dartRailRadius_abs (d : NetworkDart N) (r : I) :
    |originalDartRailRadius d (ε / 2) r| = ε / 2 * r.val := by
  have h : 0 ≤ ε / 2 * r.val := mul_nonneg (half_pos hε).le r.property.1
  obtain ⟨e,b⟩ := d
  cases b <;> simp [originalDartRailRadius, dartSignedRadius, abs_of_nonneg h]

omit [IsCancelSMul Γ ℍ] in
include hε in
private theorem dartRailRadius_signed (d : NetworkDart N) (r : I) (hr : 0 < r.val) :
    signedDartSide (!d.2) (originalDartRailRadius d (ε / 2) r) := by
  have h := mul_pos (half_pos hε) hr
  obtain ⟨e,b⟩ := d
  cases b <;> simp [signedDartSide, originalDartRailRadius, dartSignedRadius, h]

omit [IsCancelSMul Γ ℍ] in
include hε in
private theorem dartRailRadius_injective (d : NetworkDart N)
    {r s : I} (h : originalDartRailRadius d (ε / 2) r =
      originalDartRailRadius d (ε / 2) s) : r = s := by
  have hh := congrArg abs h
  rw [dartRailRadius_abs ε hε d r, dartRailRadius_abs ε hε d s] at hh
  exact Subtype.ext (mul_left_cancel₀ (half_pos hε).ne' hh)

private theorem dartRail_parameter_eq (e : N.Edge) (b : Bool) (s : I)
    (t : Icc (0 : ℝ) (N.finish e - N.start e))
    (h : dartParameter N (e,b) s = N.start e + t.val) :
    originalDartRailCoordinate G (e,b) s = (G e).parameter t := by
  rw [originalDartForwardCoordinate_parameter] at h
  unfold originalDartRailCoordinate ActualMarkedEdgeRails.dartCoordinate
  apply congrArg (G e).parameter
  apply Subtype.ext
  change (N.finish e - N.start e) * (originalDartForwardCoordinate b s).val = t.val
  exact add_left_cancel h

/-- All zero representatives of an interior graph point have the same
longitudinal coordinate, and the projected two-sided rail retains its
local open sheet, support separation and width coverage. -/
theorem projectedNetworkDartRail_interior_support (e : N.Edge) (t : ℝ)
    (ht : t ∈ Ioo (N.start e) (N.finish e)) :
    let x := N.curve e t
    let F := projectedNetworkDartRail G ε hε hWidth
    (∃ (S : Set (NetworkDart N × I)) (V : Set (OrbitSurface Γ)) (δ : ℝ),
      IsOpen S ∧ IsOpen V ∧ x ∈ V ∧ 0 < δ ∧
      (∀ p, dartPoint N p = x → p ∈ S) ∧
      (∀ p ∈ S, ∀ a : I, 0 < a.val → a.val < δ → F p.1 (p.2,a) ∈ V →
        F p.1 (p.2,a) ∉ N.support) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ a b : I,
        0 < a.val → a.val < δ → 0 < b.val → b.val < δ →
        F p.1 (p.2,a) ∈ V → F q.1 (q.2,b) ∈ V → F p.1 (p.2,a) = F q.1 (q.2,b) →
        Quot.mk (boundaryWalkRelation N R) p = Quot.mk (boundaryWalkRelation N R) q ∧ a = b) ∧
    ∀ η : ℝ, 0 < η → ∃ V : Set (OrbitSurface Γ), IsOpen V ∧ x ∈ V ∧
      V ⊆ ⋃ d, F d '' {p | p.2.val < η} := by
  let E := G e
  let x := N.curve e t
  let F := projectedNetworkDartRail G ε hε hWidth
  let C₀ := C _ (N.start_vertex e)
  let T : Icc (0 : ℝ) (N.finish e - N.start e) :=
    ⟨t-N.start e,sub_nonneg.mpr ht.1.le,sub_le_sub_right ht.2.le _⟩
  let s := E.parameter T
  let a (u : ℝ) := C₀.lift E.initial (u - N.start e)
  have hπ (u : ℝ) : OrbitSurface.projection Γ (a u) = N.curve e u := by
    change OrbitSurface.projection Γ (C₀.lift E.initial (u-N.start e)) = _
    have hd : (C₀.dart E.initial).val = (e,false) := E.initial_dart
    rw [C₀.lift_projection, hd]
    change N.curve e (N.start e + (u-N.start e)) = _
    congr 1
    ring
  have ha : Isometry a := by
    apply Isometry.of_dist_eq
    intro u v
    change dist (C₀.lift E.initial (u-N.start e)) (C₀.lift E.initial (v-N.start e)) = _
    rw [(C₀.lift_isometry E.initial).dist_eq, Real.dist_eq, Real.dist_eq]
    congr 1
    ring
  have hs₀ : 0 < s.val := by
    refine lt_of_le_of_ne s.property.1 ?_
    intro h
    have ht₀ : T = ⟨0,le_rfl,sub_nonneg.mpr (N.interval_pos e).le⟩ :=
      E.parameter.injective ((Subtype.ext h.symm : s = 0).trans E.parameter_zero.symm)
    exact (sub_pos.mpr ht.1).ne' (congrArg Subtype.val ht₀)
  have hs₁ : s.val < 1 := by
    refine lt_of_le_of_ne s.property.2 ?_
    intro h
    have ht₁ : T =
        ⟨N.finish e-N.start e,sub_nonneg.mpr (N.interval_pos e).le,le_rfl⟩ :=
      E.parameter.injective ((Subtype.ext h : s = 1).trans E.parameter_one.symm)
    exact (sub_lt_sub_right ht.2 (N.start e)).ne (congrArg Subtype.val ht₁)
  obtain ⟨V,ρ,hV,hxV,hρ,hInj,hClean⟩ := exists_clean_actual_edge_sheet N e a ha hπ t ht
  let B := ball (a t) ρ
  have hB : a t ∈ B := mem_ball_self hρ
  let frame := E.frame
  let A := frame '' (klein '' B)
  have hKlein : IsOpenMap klein := by
    change IsOpenMap ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hA : IsOpen A := frame.isOpenMap _ (hKlein _ isOpen_ball)
  have hFloor : frame (klein (a t)) = (s.val,0) := E.frame_floor T
  have hsA : (s.val,0) ∈ A := hFloor ▸ mem_image_of_mem frame (mem_image_of_mem klein hB)
  let L (b : Bool) (q : ℝ × ℝ) := frame (E.strip b q)
  have hL (b : Bool) : Continuous (L b) := frame.continuous.comp (E.strip b).continuous
  obtain ⟨K,hK,hsK,hSide,hSep,hCover⟩ := E.interior_germ s hs₀ hs₁
  let O := K ∩ (L true ⁻¹' A ∩ L false ⁻¹' A)
  have hO : IsOpen O := hK.inter ((hA.preimage (hL true)).inter (hA.preimage (hL false)))
  have hsO : (s.val,0) ∈ O := by
    refine ⟨hsK,?_,?_⟩
    · change L true (s.val,0) ∈ A
      rw [show L true (s.val,0) = (s.val,0) from E.frame_strip_zero true s]
      exact hsA
    · change L false (s.val,0) ∈ A
      rw [show L false (s.val,0) = (s.val,0) from E.frame_strip_zero false s]
      exact hsA
  have hLA (b : Bool) {q : ℝ × ℝ} (hq : q ∈ O) : L b q ∈ A := by
    cases b
    · exact hq.2.2
    · exact hq.2.1
  have hLift (b : Bool) {q : ℝ × ℝ} (hq : q ∈ O) :
      ∃ z ∈ B, E.strip b q = klein z := by
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hLA b hq
    exact ⟨z,hz,frame.injective he.symm⟩
  have hProjected (dir : Bool) (v r : I) (z : ℍ)
      (hz : E.strip (!dir) ((originalDartRailCoordinate G (e,dir) v).val,
        originalDartRailRadius (e,dir) (ε / 2) r) = klein z) :
      F (e,dir) (v,r) = OrbitSurface.projection Γ z := by
    exact projectedKleinRail_eq_projection _ _ _ _ (v,r) z hz
  obtain ⟨J,W,hJ,hsJ,hW,h0W,hJW⟩ := mem_nhds_prod_iff'.mp (hO.mem_nhds hsO)
  obtain ⟨κ,hκ,hκW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0W)
  let δ := κ / (ε / 2)
  have hδ : 0 < δ := div_pos hκ (half_pos hε)
  have hMem (dir : Bool) (v r : I) (hv : (originalDartRailCoordinate G (e,dir) v).val ∈ J)
      (hr : r.val < δ) :
      ((originalDartRailCoordinate G (e,dir) v).val,
        originalDartRailRadius (e,dir) (ε / 2) r) ∈ O := by
    apply hJW
    refine ⟨hv,hκW ?_⟩
    rw [mem_ball,Real.dist_eq,sub_zero,dartRailRadius_abs ε hε]
    calc
      ε / 2 * r.val = r.val * (ε / 2) := mul_comm _ _
      _ < κ := (lt_div_iff₀ (half_pos hε)).mp hr
  let S : Set (NetworkDart N × I) :=
    {p | p.1.1 = e ∧ (originalDartRailCoordinate G p.1 p.2).val ∈ J}
  have hCoord : Continuous (fun p : NetworkDart N × I =>
      (originalDartRailCoordinate G p.1 p.2).val) :=
    continuous_prod_of_discrete_left.mpr
      (fun d => continuous_subtype_val.comp (originalDartRailCoordinate G d).continuous)
  have hS : IsOpen S := (isOpen_discrete {d : NetworkDart N | d.1 = e}).preimage
    continuous_fst |>.inter (hJ.preimage hCoord)
  have hzero (p : NetworkDart N × I) (hp : dartPoint N p = x) : p ∈ S := by
    obtain ⟨⟨ed,dir⟩,v⟩ := p
    obtain ⟨he,hp',_,_⟩ := dartPoint_at_edge_interior N ((ed,dir),v) e t ht hp
    change ed = e at he
    subst ed
    have hPar : dartParameter N (e,dir) v = N.start e + T.val := by
      rw [hp']
      change t = N.start e + (t-N.start e)
      ring
    change e = e ∧ (originalDartRailCoordinate G (e,dir) v).val ∈ J
    rw [dartRail_parameter_eq G e dir v T hPar]
    exact ⟨rfl,hsJ⟩
  constructor
  · refine ⟨S,V,δ,hS,hV,hxV,hδ,hzero,?_,?_⟩
    · rintro ⟨⟨ed,dir⟩,v⟩ ⟨hed,hv⟩ r hr₀ hr hFV hGraph
      change ed = e at hed
      subst ed
      let q := ((originalDartRailCoordinate G (e,dir) v).val,
        originalDartRailRadius (e,dir) (ε / 2) r)
      have hq : q ∈ O := hMem dir v r hv hr
      obtain ⟨z,hz,hzq⟩ := hLift (!dir) hq
      have hPr := hProjected dir v r z hzq
      obtain ⟨u,hu,rfl⟩ := hClean z hz (hPr ▸ hFV) (hPr ▸ hGraph)
      let U : Icc (0 : ℝ) (N.finish e - N.start e) :=
        ⟨u-N.start e,sub_nonneg.mpr hu.1.le,sub_le_sub_right hu.2.le _⟩
      have hFz : (L (!dir) q).2 = 0 := by
        change (frame (E.strip (!dir) q)).2 = 0
        rw [hzq]
        exact congrArg Prod.snd (E.frame_floor U)
      have hSide' := hSide (!dir) q hq.1 (dartRailRadius_signed ε hε (e,dir) r hr₀)
      rw [hFz] at hSide'
      cases dir <;> simp [signedDartSide] at hSide'
    · rintro ⟨⟨ed,b⟩,u⟩ ⟨hed,hu⟩ ⟨⟨ed',c⟩,v⟩ ⟨hed',hv⟩ r s' hr₀ hr hs'₀ hs' _ _ he
      change ed = e at hed
      change ed' = e at hed'
      subst ed
      subst ed'
      let p := ((originalDartRailCoordinate G (e,b) u).val,
        originalDartRailRadius (e,b) (ε / 2) r)
      let q := ((originalDartRailCoordinate G (e,c) v).val,
        originalDartRailRadius (e,c) (ε / 2) s')
      have hp : p ∈ O := hMem b u r hu hr
      have hq : q ∈ O := hMem c v s' hv hs'
      obtain ⟨z,hz,hzp⟩ := hLift (!b) hp
      obtain ⟨w,hw,hwq⟩ := hLift (!c) hq
      have he' := (hProjected b u r z hzp).symm.trans (he.trans (hProjected c v s' w hwq))
      have hzw := hInj hz hw he'
      have hL' : L (!b) p = L (!c) q := by
        change frame (E.strip (!b) p) = frame (E.strip (!c) q)
        rw [hzp, hwq, hzw]
      obtain ⟨hd,hpq⟩ := hSep _ _ _ _ hp.1 hq.1
        (dartRailRadius_signed ε hε (e,b) r hr₀)
        (dartRailRadius_signed ε hε (e,c) s' hs'₀) hL'
      have hb : b = c := Bool.not_injective hd
      subst c
      have huv : u = v := (originalDartRailCoordinate G (e,b)).injective
        (Subtype.ext (congrArg Prod.fst hpq))
      have hrs : r = s' := dartRailRadius_injective ε hε (e,b) (congrArg Prod.snd hpq)
      exact ⟨by rw [huv],hrs⟩
  · intro η hη
    let μ := min η 1
    let k := ε / 2 * μ
    have hμ : 0 < μ := lt_min hη zero_lt_one
    have hk : 0 < k := mul_pos (half_pos hε) hμ
    let O' := O ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-k) k)
    have hO' : IsOpen O' := hO.inter (isOpen_Ioo.prod isOpen_Ioo)
    have hsO' : (s.val,0) ∈ O' := ⟨hsO,⟨⟨hs₀,hs₁⟩,⟨neg_lt_zero.mpr hk,hk⟩⟩⟩
    obtain ⟨P,hP,hsP,hPcover⟩ := hCover O' hO' hsO'
    let Q := OrbitSurface.projection Γ '' (B ∩ (frame ∘ klein) ⁻¹' P)
    have hQ : IsOpen Q := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      (isOpen_ball.inter (hP.preimage (frame.continuous.comp continuous_klein)))
    have hPcenter : frame (klein (a t)) ∈ P := by rw [hFloor]; exact hsP
    refine ⟨Q,hQ,⟨a t,⟨hB,hPcenter⟩,hπ t⟩,?_⟩
    rintro x' ⟨z,⟨hz,hzP⟩,rfl⟩
    have hzFrame : frame (klein z) ∈ P := hzP
    have hEither := hPcover hzFrame
    have hRepresent (b : Bool) (q : ℝ × ℝ) (hq : q ∈ O')
        (hsgn : if b then 0 ≤ q.2 else q.2 ≤ 0)
        (hqEq : L b q = frame (klein z)) :
        OrbitSurface.projection Γ z ∈ ⋃ d, F d '' {p | p.2.val < η} := by
      let d : NetworkDart N := (e,!b)
      let w : I := ⟨q.1,hq.2.1.1.le,hq.2.1.2.le⟩
      let v := (originalDartRailCoordinate G d).symm w
      have hab : |q.2| < k := abs_lt.mpr hq.2.2
      have hb : |q.2| / (ε / 2) < μ := (div_lt_iff₀ (half_pos hε)).mpr
        (by rw [mul_comm]; exact hab)
      let r : I := ⟨|q.2| / (ε / 2),div_nonneg (abs_nonneg _) (half_pos hε).le,
        hb.le.trans (min_le_right _ _)⟩
      have hLong : (originalDartRailCoordinate G d v).val = q.1 :=
        congrArg Subtype.val ((originalDartRailCoordinate G d).apply_symm_apply w)
      have hrad : originalDartRailRadius d (ε / 2) r = q.2 := by
        have hscale : ε / 2 * r.val = |q.2| := by
          change ε / 2 * (|q.2| / (ε / 2)) = _
          rw [mul_comm,div_mul_cancel₀ _ (half_pos hε).ne']
        cases b
        · change q.2 ≤ 0 at hsgn
          change -(ε / 2 * r.val) = q.2
          rw [hscale,abs_of_nonpos hsgn,neg_neg]
        · change 0 ≤ q.2 at hsgn
          change ε / 2 * r.val = q.2
          rw [hscale,abs_of_nonneg hsgn]
      have hStrip : E.strip b q = klein z := frame.injective hqEq
      have hz' : E.strip (!d.2) ((originalDartRailCoordinate G d v).val,
          originalDartRailRadius d (ε / 2) r) = klein z := by
        rw [hLong,hrad]
        simpa only [d,Bool.not_not] using hStrip
      refine mem_iUnion.mpr ⟨d,⟨(v,r),hb.trans_le (min_le_left _ _),?_⟩⟩
      exact hProjected (!b) v r z hz'
    rcases hEither with ⟨q,hq,he⟩ | ⟨q,hq,he⟩
    · exact hRepresent true q hq.1.2 hq.2 he
    · exact hRepresent false q hq.1.2 hq.2 he

end WP.V5.Stage1.GeodesicNeighborhood
