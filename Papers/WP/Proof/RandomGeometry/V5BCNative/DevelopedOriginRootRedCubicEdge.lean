import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedEdge
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCutRootFrame
import Papers.WP.Proof.Local.ConformalWitness.ChordGerms.ChordTransport

/-! Each complete finite cubic red edge has one fixed deck lift into the
original root-anchored width-one red development. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.Representation

/-- One fixed atlas phase assigns the original root representatives to
all distinct nearest-origin pairs, with explicit deck lifts. -/
theorem actual_origin_nearest_pair_root_frontier_with_phase (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let Δ := R.cusps.lift.group
    let M (e : Δ) := A⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let P := finiteOriginUnitFrame t R
    ∃ d : Δ, ∀ a b : Δ, originKleinPole (M a) ≠ originKleinPole (M b) →
      let δ := d*a⁻¹
      let σ := (d*b⁻¹)*δ⁻¹
      let N := inFrame P (σ:SL(2,ℝ))
      N 1 0 ≠ 0 ∧ ∀ z : ℍ, (M a • z).im = (M b • z).im →
        (∀ e : Δ, (M e • z).im ≤ (M a • z).im) →
        let q := (P⁻¹*(δ:SL(2,ℝ))) • z
        q ∈ frontier (originHeightCell Δ P) ∧
          (N 1 0*q.re+N 1 1)^2+(N 1 0*q.im)^2 = 1 ∧
          N • q ∈ frontier (originHeightCell Δ P) ∧ (N • q).im = q.im ∧
          ∀ n : ℤ, (N • q).re ≠ q.re+(n:ℝ) := by
  intro i A Δ M P
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨d,τ,hShift⟩ := finiteOriginUnitFrame_atlas_shift t R
  change ∀ z : ℍ, (P⁻¹*(d:SL(2,ℝ))*A) • z = τ +ᵥ z at hShift
  refine ⟨d,?_⟩
  intro a b hNe
  obtain ⟨p,hp,hPrimitive⟩ := finiteOriginUnitFrame_primitive t R
  let D (e : Δ) := d*e⁻¹
  let root (e : Δ) (z : ℍ) := (P⁻¹*(D e:SL(2,ℝ))) • z
  let σ := D b*(D a)⁻¹
  let N := inFrame P (σ:SL(2,ℝ))
  have hTranslate (e : Δ) (z : ℍ) : root e z = τ +ᵥ (M e • z) := by
    change (P⁻¹*(D e:SL(2,ℝ))) • z = _
    rw [←hShift,←mul_smul]
    congr 1
    simp only [D,M,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hH (e : Δ) (z : ℍ) : (root e z).im = (M e • z).im := by
    rw [hTranslate,UpperHalfPlane.vadd_im]
  have hLift (δ e e' : Δ) (he : δ*D e = D e') (z : ℍ) :
      inFrame P (δ:SL(2,ℝ)) • root e z = root e' z := by
    change inFrame P (δ:SL(2,ℝ)) • ((P⁻¹*(D e:SL(2,ℝ))) • z) = _
    rw [←mul_smul]
    have hM : inFrame P (δ:SL(2,ℝ))*(P⁻¹*(D e:SL(2,ℝ))) =
        P⁻¹*((δ*D e:Δ):SL(2,ℝ)) := by
      simp only [inFrame,Subgroup.coe_mul]
      group
    rw [hM,he]
  have hPair (z : ℍ) : N • root a z = root b z :=
    hLift σ a b (by dsimp only [σ]; group) z

  have hPower (n : ℤ) (z : ℍ) : inFrame P (((p^n:Δ):SL(2,ℝ))) • z = (n:ℝ) +ᵥ z := by
    have h := framed_parabolic_zpow P p 1 hPrimitive n z
    rw [mul_one] at h
    change (P⁻¹*((p^n:Δ):SL(2,ℝ))*P) • z = _
    rw [mul_smul,mul_smul,Subgroup.coe_zpow,h,inv_smul_smul]
  have hNever : ¬ ∀ z : ℍ, (N • z).im = z.im := by
    intro hU
    have hi (z : ℍ) : 1/(M b • z).im = 1/(M a • z).im := by
      have h := hU (root a z)
      rw [hPair,hH,hH] at h
      rw [h]
    exact hNe (originKleinPole_eq_of_scaled_height (M a) (M b) one_pos hi).1
  have hhN : N 1 0 ≠ 0 := by
    intro he
    obtain ⟨n,hn⟩ := upper_in_frame_is_power Δ P p σ hp hPrimitive he
    apply hNever
    intro z
    change (inFrame P (σ:SL(2,ℝ)) • z).im = z.im
    rw [hn,hPower,UpperHalfPlane.vadd_im]
  refine ⟨hhN,fun z hEq hMax => ?_⟩
  let q := root a z
  have hCellFor (a : Δ) (hMax : ∀ e : Δ, (M e • z).im ≤ (M a • z).im) :
      root a z ∈ originHeightCell Δ P := by
    intro e
    let e' := (d⁻¹*(e*D a))⁻¹
    have he : e*D a = D e' := by dsimp only [e',D]; group
    change (inFrame P (e:SL(2,ℝ)) • root a z).im ≤ (root a z).im
    rw [hLift e a e' he,hH,hH]
    exact hMax e'
  have hCell : q ∈ originHeightCell Δ P := hCellFor a hMax
  have hCell' : N • q ∈ originHeightCell Δ P := by
    change N • root a z ∈ _
    rw [hPair]
    exact hCellFor b (fun e => (hMax e).trans_eq hEq)
  have hTie : (N • q).im = q.im := by
    change (N • root a z).im = (root a z).im
    rw [hPair,hH,hH,hEq]
  have hFront : q ∈ frontier (originHeightCell Δ P) :=
    (finiteOrigin_actual_red_frontier_iff_deck_tie t R q).mpr ⟨hCell,σ,hhN,hTie⟩
  have hRev : inFrame P ((σ⁻¹:Δ):SL(2,ℝ)) = N⁻¹ := by
    simp only [N,inFrame,Subgroup.coe_inv,mul_inv_rev,inv_inv]
    group
  have hNZ' : inFrame P ((σ⁻¹:Δ):SL(2,ℝ)) 1 0 ≠ 0 := by
    rw [hRev,Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact neg_ne_zero.mpr hhN
  have hTie' : (inFrame P ((σ⁻¹:Δ):SL(2,ℝ)) • (N • q)).im = (N • q).im := by
    rw [hRev,inv_smul_smul,hTie]
  have hFront' : N • q ∈ frontier (originHeightCell Δ P) :=
    (finiteOrigin_actual_red_frontier_iff_deck_tie t R (N • q)).mpr ⟨hCell',σ⁻¹,hNZ',hTie'⟩
  have hDistinct (n : ℤ) : (N • q).re ≠ q.re+(n:ℝ) := by
    intro hRe
    have hSame : N • q = (n:ℝ) +ᵥ q := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · change (N • q).re = ((n:ℝ) +ᵥ q).re
        rw [UpperHalfPlane.vadd_re,add_comm,hRe]
      · change (N • q).im = ((n:ℝ) +ᵥ q).im
        rw [UpperHalfPlane.vadd_im,hTie]
    have hAction (e : Δ) : P • (inFrame P (e:SL(2,ℝ)) • q) = e • (P • q) := by
      change P • ((P⁻¹*(e:SL(2,ℝ))*P) • q) = (e:SL(2,ℝ)) • (P • q)
      rw [mul_smul,mul_smul,smul_inv_smul]
    have hOn : P • (inFrame P (σ:SL(2,ℝ)) • q) =
        P • (inFrame P (((p^n:Δ):SL(2,ℝ))) • q) := by
      rw [hPower]
      exact congrArg (fun z : ℍ => P • z) hSame
    rw [hAction,hAction] at hOn
    have he : σ = p^n := IsCancelSMul.right_cancel σ (p^n) (P • q) hOn
    apply hNever
    intro w
    change (inFrame P (σ:SL(2,ℝ)) • w).im = w.im
    rw [he,hPower,UpperHalfPlane.vadd_im]
  let E := (N 1 0*q.re+N 1 1)^2+(N 1 0*q.im)^2
  have hE : 0 < E := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_ne_zero (mul_ne_zero hhN q.im_pos.ne'))
  have hRatio : (N • q).im = q.im/E := by
    let g := Matrix.SpecialLinearGroup.mapGL ℝ N
    have hDet : g.det.val = 1 := N.det_coe
    change (g • q).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq,hDet,abs_one,one_mul]
    congr 1
    change Complex.normSq ((N 1 0:ℂ)*(q:ℂ)+N 1 1) = _
    simp [E,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  have hTieFormula := hTie
  rw [hRatio] at hTieFormula
  have hOne : E = 1 := mul_left_cancel₀ q.im_pos.ne'
    (by simpa only [mul_one] using ((div_eq_iff hE.ne').mp hTieFormula).symm)
  exact ⟨hFront,hOne,hFront',hTie,hDistinct⟩

/-- A pair of distinct maximizers on the same original origin orbit gives
one root-frame lift and one competing deck element, uniformly for every
point of the pair's nearest locus. -/
theorem actual_origin_nearest_pair_root_frontier (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a b : R.cusps.lift.group) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let Δ := R.cusps.lift.group
    let M (e : Δ) := A⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let P := finiteOriginUnitFrame t R
    originKleinPole (M a) ≠ originKleinPole (M b) →
    ∃ δ σ : Δ, let N := inFrame P (σ:SL(2,ℝ))
      N 1 0 ≠ 0 ∧ ∀ z : ℍ, (M a • z).im = (M b • z).im →
        (∀ e : Δ, (M e • z).im ≤ (M a • z).im) →
        let q := (P⁻¹*(δ:SL(2,ℝ))) • z
        q ∈ frontier (originHeightCell Δ P) ∧
          (N 1 0*q.re+N 1 1)^2+(N 1 0*q.im)^2 = 1 ∧
          N • q ∈ frontier (originHeightCell Δ P) ∧ (N • q).im = q.im ∧
          ∀ n : ℤ, (N • q).re ≠ q.re+(n:ℝ) := by
  intro i A Δ M P hNe
  obtain ⟨d,hPhase⟩ := actual_origin_nearest_pair_root_frontier_with_phase t R
  exact ⟨d*a⁻¹,(d*b⁻¹)*(d*a⁻¹)⁻¹,hPhase a b hNe⟩

/-- One genuine cubic edge has an entire lift on one actual circular arc
of the root-width-one red graph. The lift precedes the point quantifier. -/
theorem actual_finite_cubic_edge_root_red_arc (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (hW : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
    let D := (d:SL(2,ℝ))*finiteOriginKleinChart t R w
    let p := Real.sin ab.1 / Real.sin (ab.1+ab.2)
    let q := Real.sin ef.1 / Real.sin (ef.1+ef.2)
    ∃ (z y : ℍ) (δ σ : Δ),
      z.re = p*Real.cos ab.2 ∧ z.im = p*Real.sin ab.2 ∧
      y.re = q*Real.cos ef.2 ∧ y.im = q*Real.sin ef.2 ∧
      let N := inFrame P (σ:SL(2,ℝ))
      N 1 0 ≠ 0 ∧ ∀ u : ℍ, klein u ∈ segment ℝ (klein (B • z)) (klein (D • y)) →
        let x := (P⁻¹*(δ:SL(2,ℝ))) • u
        x ∈ frontier (originHeightCell Δ P) ∧
          (N 1 0*x.re+N 1 1)^2+(N 1 0*x.im)^2 = 1 ∧
          N • x ∈ frontier (originHeightCell Δ P) ∧ (N • x).im = x.im ∧
          ∀ m : ℤ, (N • x).re ≠ x.re+(m:ℝ) := by
  intro Δ P B D p q
  obtain ⟨z,y,a,b,hzr,hzi,hyr,hyi,_,_,hNe,hEdge⟩ :=
    actual_adjacent_cubic_red_edge_eq_voronoi t R hN v w ab ef hV hW j k hSide d
  obtain ⟨δ,σ,hNZ,hFront⟩ := actual_origin_nearest_pair_root_frontier t R a b hNe
  exact ⟨z,y,δ,σ,hzr,hzi,hyr,hyi,hNZ,fun u hu => hFront u ((hEdge u).mp hu).1 ((hEdge u).mp hu).2⟩

/-- The abscissas of an entire actual finite red chord form exactly the
closed interval of its two physical endpoints in the root frame. -/
theorem finiteOrigin_root_red_chord_abscissa_image (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (u v : ℍ) (S : SL(2,ℝ))
    (hRed : ∀ z : ℍ, klein z ∈ segment ℝ (klein u) (klein v) →
      S • z ∈ frontier (originHeightCell R.cusps.lift.group (finiteOriginUnitFrame t R))) :
    (fun z : ℍ => (S • z).re) '' (klein ⁻¹' segment ℝ (klein u) (klein v)) =
      uIcc (S • u).re (S • v).re := by
  let Δ := R.cusps.lift.group
  let P := finiteOriginUnitFrame t R
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let f (s : unitInterval) := (S • kleinSegment u v s).re
  have hIn (s : unitInterval) : klein (kleinSegment u v s) ∈ segment ℝ (klein u) (klein v) := by
    refine ⟨1-(s:ℝ),s,sub_nonneg.mpr s.property.2,s.property.1,by ring,?_⟩
    exact (klein_kleinSegment u v s).symm
  have hf₀ : f 0 = (S • u).re :=
    congrArg (fun z : ℍ => (S • z).re) (kleinSegment_zero u v)
  have hf₁ : f 1 = (S • v).re :=
    congrArg (fun z : ℍ => (S • z).re) (kleinSegment_one u v)
  have hOriginal : (fun z : ℍ => (S • z).re) '' (klein ⁻¹' segment ℝ (klein u) (klein v)) = range f := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨a,b,ha,hb,hab,he⟩ := hz
      let s : unitInterval := ⟨b,hb,by linarith only [hab,ha]⟩
      have hZ : kleinSegment u v s = z := by
        apply klein_injective
        rw [klein_kleinSegment]
        change (1-b) • klein u+b • klein v = klein z
        rw [show 1-b = a by linarith only [hab]]
        exact he
      exact ⟨s,by dsimp only [f]; rw [hZ]⟩
    · rintro ⟨s,rfl⟩
      exact ⟨kleinSegment u v s,hIn s,rfl⟩
  rw [hOriginal,←hf₀,←hf₁]
  by_cases h : u = v
  · subst v
    have hSame (s : unitInterval) : f s = (S • u).re := by
      dsimp only [f]
      rw [kleinSegment_same]
    rw [hSame 0,hSame 1,uIcc_self]
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact Set.mem_singleton_iff.mpr (hSame s)
    · intro hx
      exact ⟨0,(hSame 0).trans (Set.mem_singleton_iff.mp hx).symm⟩
  have hContinuous : Continuous f := UpperHalfPlane.continuous_re.comp
    ((continuous_const_smul S).comp ((continuous_kleinSegment u).comp (continuous_const.prodMk continuous_id)))
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have hIm (s : unitInterval) : (S • kleinSegment u v s).im =
      originRedHeight Δ P (f s) := by
    have hs := hRed (kleinSegment u v s) (hIn s)
    change S • kleinSegment u v s ∈ frontier (originHeightCell Δ P) at hs
    rw [frontier_originHeightCell_eq_red_graph Δ P p hp hForm] at hs
    exact hs
  have hInjective : Function.Injective f := by
    intro s r hs
    apply WP.V5.Local.ConformalWitness.ChordGerms.chord_injective h
    apply MulAction.injective S
    exact UpperHalfPlane.ext (Complex.ext hs ((hIm s).trans
      ((congrArg (originRedHeight Δ P) hs).trans (hIm r).symm)))
  refine subset_antisymm ?_ ((isPreconnected_range hContinuous).ordConnected.uIcc_subset
    (mem_range_self 0) (mem_range_self 1))
  rintro x ⟨s,rfl⟩
  rcases hContinuous.strictMono_of_inj_boundedOrder' hInjective with hm | hm
  · rw [uIcc_of_le (hm.monotone (show (0:unitInterval) ≤ 1 from bot_le))]
    exact ⟨hm.monotone bot_le,hm.monotone le_top⟩
  · rw [uIcc_of_ge (hm.antitone (show (0:unitInterval) ≤ 1 from bot_le))]
    exact ⟨hm.antitone le_top,hm.antitone bot_le⟩


/-- The two actual root-frame copies of a complete cubic edge have the
exact endpoint-bounded abscissa windows, with pointwise distinct
abscissas modulo the actual unit period. -/
theorem actual_finite_cubic_edge_root_abscissa_windows (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (hW : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
    let D := (d:SL(2,ℝ))*finiteOriginKleinChart t R w
    let p := Real.sin ab.1 / Real.sin (ab.1+ab.2)
    let q := Real.sin ef.1 / Real.sin (ef.1+ef.2)
    ∃ (z y : ℍ) (δ σ : Δ),
      z.re = p*Real.cos ab.2 ∧ z.im = p*Real.sin ab.2 ∧
      y.re = q*Real.cos ef.2 ∧ y.im = q*Real.sin ef.2 ∧
      let S := P⁻¹*(δ:SL(2,ℝ))
      let T := inFrame P (σ:SL(2,ℝ))*S
      let Z := B • z
      let Y := D • y
      let E := klein ⁻¹' segment ℝ (klein Z) (klein Y)
      (fun u : ℍ => (S • u).re) '' E = uIcc (S • Z).re (S • Y).re ∧
        (fun u : ℍ => (T • u).re) '' E = uIcc (T • Z).re (T • Y).re ∧
        ∀ u ∈ E, ∀ m : ℤ, (T • u).re ≠ (S • u).re+(m:ℝ) := by
  intro Δ P B D p q
  obtain ⟨z,y,δ,σ,hzr,hzi,hyr,hyi,_,hArc⟩ :=
    actual_finite_cubic_edge_root_red_arc t R hN v w ab ef hV hW j k hSide d
  let S := P⁻¹*(δ:SL(2,ℝ))
  let N := inFrame P (σ:SL(2,ℝ))
  let T := N*S
  let Z := B • z
  let Y := D • y
  refine ⟨z,y,δ,σ,hzr,hzi,hyr,hyi,?_,?_,?_⟩
  · exact finiteOrigin_root_red_chord_abscissa_image t R Z Y S (fun u hu => (hArc u hu).1)
  · apply finiteOrigin_root_red_chord_abscissa_image t R Z Y T
    intro u hu
    change (N*S) • u ∈ _
    rw [mul_smul]
    exact (hArc u hu).2.2.1
  · intro u hu m
    change ((N*S) • u).re ≠ (S • u).re+(m:ℝ)
    rw [mul_smul]
    exact (hArc u hu).2.2.2.2 m


end WP.V5.Brownian.BC
