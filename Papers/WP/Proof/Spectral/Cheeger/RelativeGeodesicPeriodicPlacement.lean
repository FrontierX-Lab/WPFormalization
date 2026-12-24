import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Math.Analysis.SmoothPolygonArcFamily
import Math.Analysis.RelativeSmoothPolygonArc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularArcMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicInnerChartSupport
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRailEscape
import Mathlib.Algebra.Order.ToIntervalMod
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion

noncomputable section CleanJordanDiskThickening

/-! A clean compact charted cap admits a larger topological open disk
inside every permitted sheet, with a connected unbounded exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open Set Metric

namespace WP.Spectral.RelativeGeodesic

private theorem isPreconnected_compl_planar_open_ball {r : ℝ} (hr : 0<r) :
    IsPreconnected (ball (0 : ℂ) r)ᶜ := by
  let polar : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have hPolar : Continuous polar := continuous_fst.smul continuous_snd
  have hSphere : IsPreconnected (sphere (0 : ℂ) 1) :=
    (isConnected_sphere (by simp) (0 : ℂ) (by norm_num : 0 ≤ (1 : ℝ))).isPreconnected
  have hImage : polar '' (Ici r ×ˢ sphere (0 : ℂ) 1) = (ball (0 : ℂ) r)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
      have hu' : ‖u‖=1 := by simpa only [mem_sphere,dist_zero_right] using hu
      have hn : ‖t • u‖=t := by
        rw [norm_smul,hu',Real.norm_eq_abs,abs_of_pos (hr.trans_le ht),mul_one]
      change ¬dist (t • u) 0<r
      rw [dist_zero_right,hn,not_lt]
      exact ht
    · intro hz
      have hz' : r ≤ ‖z‖ := by simpa only [mem_compl_iff,mem_ball,dist_zero_right,not_lt] using hz
      have hn : 0<‖z‖ := hr.trans_le hz'
      refine ⟨(‖z‖,‖z‖⁻¹ • z),⟨hz',?_⟩,?_⟩
      · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      · change ‖z‖ • (‖z‖⁻¹ • z)=z
        rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  rw [←hImage]
  exact (isPreconnected_Ici.prod hSphere).image _ hPolar.continuousOn

private theorem not_isBounded_compl_planar_open_ball (r : ℝ) :
    ¬ Bornology.IsBounded (ball (0 : ℂ) r)ᶜ := by
  intro h
  obtain ⟨a,ha⟩ := h.subset_closedBall (0 : ℂ)
  let x := max 0 (max r a)+1
  have hx : 0<x := by dsimp [x]; linarith [le_max_left (0 : ℝ) (max r a)]
  have hxr : r<x := by dsimp [x]; linarith [(le_max_left r a).trans (le_max_right (0:ℝ) (max r a))]
  have hxa : a<x := by dsimp [x]; linarith [(le_max_right r a).trans (le_max_right (0:ℝ) (max r a))]
  have hd : dist (x : ℂ) 0=x := by
    rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  have hOut : (x : ℂ) ∈ (ball (0 : ℂ) r)ᶜ := by
    change ¬dist (x : ℂ) 0<r
    rw [hd]
    exact hxr.not_gt
  exact hxa.not_ge (by simpa only [mem_closedBall,hd] using ha hOut)

/-- A compact disk chart can be enlarged inside a given open sheet.
Under any ambient planar chart with a proper metric, its exterior
remains connected and unbounded. -/
theorem exists_clean_charted_disk_neighborhood
    {Y P : Type*} [TopologicalSpace Y] [MetricSpace P] [ProperSpace P]
    (e : ℂ ≃ₜ Y) (c : Y ≃ₜ P) (K V : Set Y) (hV : IsOpen V)
    (hK : e '' closedBall (0 : ℂ) 1 = K) (hKV : K ⊆ V) :
    ∃ U : Set Y, IsOpen U ∧ K ⊆ U ∧ U ⊆ V ∧
      IsPreconnected (c '' U)ᶜ ∧ ¬ Bornology.IsBounded (c '' U)ᶜ := by
  have hIn : closedBall (0 : ℂ) 1 ⊆ e ⁻¹' V := by
    intro x hx
    exact hKV (hK ▸ mem_image_of_mem e hx)
  obtain ⟨ε,hε,hThick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hV.preimage e.continuous) hIn
  rw [thickening_closedBall hε zero_le_one] at hThick
  let r := ε+1
  let U := e '' ball (0 : ℂ) r
  have hr : 0<r := by dsimp [r]; positivity
  have hKU : K ⊆ U := by
    rw [←hK]
    apply image_mono
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [r]; linarith))
  have hUV : U ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hThick hx
  let E := e.trans c
  have he : (c '' U)ᶜ=E '' (ball (0 : ℂ) r)ᶜ := by
    rw [E.image_compl]
    change (c '' (e '' ball (0 : ℂ) r))ᶜ = ((c ∘ e) '' ball (0 : ℂ) r)ᶜ
    rw [image_comp]
  refine ⟨U,e.isOpenMap _ isOpen_ball,hKU,hUV,?_,?_⟩
  · rw [he]
    exact (isPreconnected_compl_planar_open_ball hr).image _ E.continuous.continuousOn
  · rw [he]
    intro hb
    apply not_isBounded_compl_planar_open_ball r
    have hInverse := (hb.isCompact_closure.image E.symm.continuous).isBounded
    apply hInverse.subset
    intro x hx
    exact ⟨E x,subset_closure (mem_image_of_mem E hx),E.symm_apply_apply x⟩


end WP.Spectral.RelativeGeodesic

end CleanJordanDiskThickening

noncomputable section RoundedFixedSecantLocality

/-! The local moving-vertex smoothing leaves genuinely fixed cells
unchanged through the whole phase, including the adjacent rounded bands. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open Set

namespace WP.Spectral.RelativeGeodesic

/-- A rounded point depends only on its incident original timed cells.
Thus a frozen interval of old vertices leaves every rounded point
whose incident cells lie in that interval constant in phase. -/
theorem rounded_polygon_phase_eq_of_fixed_incident_vertices
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℝ → E) (F : ℝ × ℝ → E) (round : ℝ → ℝ)
    {r d : ℝ} (hr : 0 < r) (hd : 8*r<d) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i) :
    let v (i : ℕ) (s : ℝ) := (t (i+1)-t i)⁻¹ • (w (i+1) s-w i s)
    let A (i : ℕ) (s x : ℝ) := w i s+(x-t i) • v i s
    (∀ s x, x≤t 1-r → F (s,x)=A 0 s x) →
    (∀ s x, t n+r≤x → F (s,x)=A n s x) →
    (∀ i<n, ∀ s x, x∈Icc (t i+r) (t (i+1)-r) → F (s,x)=A i s x) →
    (∀ i<n, ∀ s x, x∈Icc (t (i+1)-r) (t (i+1)+r) →
      F (s,x)=A i s x+round (x-t (i+1)) • (v (i+1) s-v i s)) →
    ∀ (s x : ℝ), x∈Icc (t 0) (t (n+1)) →
      (∀ i≤n, x∈Icc (t i-r) (t (i+1)+r) → w i s=w i 0 ∧ w (i+1) s=w (i+1) 0) →
      F (s,x)=F (0,x) := by
  let v (i : ℕ) (s : ℝ) := (t (i+1)-t i)⁻¹ • (w (i+1) s-w i s)
  let A (i : ℕ) (s x : ℝ) := w i s+(x-t i) • v i s
  dsimp only
  intro hLeft hRight hMiddle hCorner s x hx hFixed
  have hLocal (i : ℕ) (hi : i≤n) (hx' : x∈Icc (t i-r) (t (i+1)+r)) :
      v i s=v i 0 ∧ A i s x=A i 0 x := by
    obtain ⟨h₀,h₁⟩ := hFixed i hi hx'
    have he : v i s=v i 0 := by simp only [v,h₀,h₁]
    exact ⟨he,by simp only [A,h₀,he]⟩
  have hSide (i : ℕ) (hi : i≤n) (hx' : x∈Icc (t i+r) (t (i+1)-r)) :
      F (s,x)=F (0,x) := by
    have he := (hLocal i hi ⟨by linarith [hx'.1],by linarith [hx'.2]⟩).2
    by_cases hi' : i<n
    · rw [hMiddle i hi' s x hx', hMiddle i hi' 0 x hx']
      exact he
    have hn' : i=n := by omega
    subst i
    rw [hRight s x hx'.1,hRight 0 x hx'.1]
    exact he
  have hd' : 0<d := by linarith
  rcases nearby_polygon_parameters_one_corner_or_side t ht n hn hr hd hGap hx hx le_rfl
    (by rw [sub_self]; positivity) with ⟨i,hi,hWindow⟩ | hStart | hEnd | ⟨i,hi,hWindow⟩
  · have hX := hWindow ⟨le_rfl,le_rfl⟩
    by_cases hL : x≤t (i+1)-r
    · exact hSide i hi.le ⟨hX.1,hL⟩
    by_cases hR : t (i+1)+r≤x
    · exact hSide (i+1) (by omega) ⟨hR,hX.2⟩
    have hC : x∈Icc (t (i+1)-r) (t (i+1)+r) := ⟨le_of_not_ge hL,le_of_not_ge hR⟩
    obtain ⟨hvi,hAi⟩ := hLocal i hi.le ⟨by linarith [hX.1],hC.2⟩
    have hvj := (hLocal (i+1) (by omega) ⟨hC.1,by linarith [hX.2]⟩).1
    rw [hCorner i hi s x hC,hCorner i hi 0 x hC]
    change A i s x+round (x-t (i+1)) • (v (i+1) s-v i s)=_
    rw [hAi,hvi,hvj]
  · rw [hLeft s x hStart,hLeft 0 x hStart]
    exact (hLocal 0 (Nat.zero_le _) ⟨by linarith [hx.1],by linarith⟩).2
  · rw [hRight s x hEnd,hRight 0 x hEnd]
    exact (hLocal n le_rfl ⟨by linarith,by linarith [hx.2]⟩).2
  · exact hSide i hi.le (hWindow ⟨le_rfl,le_rfl⟩)


end WP.Spectral.RelativeGeodesic

end RoundedFixedSecantLocality

noncomputable section UniformRegularArcCollarExtension

/-! One wider arc interval works for the whole compact family. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Function Metric Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

private theorem dist_clamp_lt_of_mem_wider_Icc {x a b ε : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (hx : x ∈ Icc (a-ε/2) (b+ε/2)) :
    min b (max a x) ∈ Icc a b ∧ dist x (min b (max a x)) < ε := by
  refine ⟨⟨le_min hab (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  by_cases hxa : x < a
  · rw [max_eq_left hxa.le,min_eq_right hab,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxa.le)]
    linarith [hx.1]
  rw [max_eq_right (le_of_not_gt hxa)]
  by_cases hxb : x ≤ b
  · rw [min_eq_right hxb,dist_self]
    exact hε
  rw [min_eq_left (le_of_not_ge hxb),Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxb))]
  linarith [hx.2]

/-- A compact smooth family of embedded regular arcs remains embedded
and regular on one wider interval. The unchanged endpoints can be
padded while keeping any open tracking sheet and open terminal side. -/
theorem exists_uniform_regular_arc_collar_extension
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) {a b : ℝ} (hab : a ≤ b)
    (U Z : Set ℂ) (hU : IsOpen U) (hZ : IsOpen Z)
    (hInj : ∀ s : unitInterval, InjOn (fun x => F (s.val,x)) (Icc a b))
    (hReg : ∀ (s : unitInterval) x, x ∈ Icc a b → deriv (fun y => F (s.val,y)) x ≠ 0)
    (hImage : ∀ s : unitInterval, MapsTo (fun x => F (s.val,x)) (Icc a b) U)
    (hEnd : MapsTo (fun x => F (1,x)) (Icc a b) Z) :
    ∃ ε > (0 : ℝ), ∀ η ∈ Ioo 0 ε,
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) (Icc (a-η) (b+η))) ∧
      (∀ (s : unitInterval) x, x ∈ Icc (a-η) (b+η) → deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      (∀ s : unitInterval, MapsTo (fun x => F (s.val,x)) (Icc (a-η) (b+η)) U) ∧
      MapsTo (fun x => F (1,x)) (Icc (a-η) (b+η)) Z := by
  let D (p : ℝ × ℝ) := deriv (fun y => F (p.1,y)) p.2
  have hSlice (s : ℝ) : ContDiff ℝ ∞ (fun y => F (s,y)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hD : Continuous D := by
    have he : D = fun p => fderiv ℝ F p (0,1) := by
      funext p
      have hPair : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((hF.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hPair).deriv
    rw [he]
    exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  let J := Icc a b
  let domain : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (J ×ˢ J)
  let Sep : Set (ℝ × ℝ × ℝ) := {p | F (p.1,p.2.1)=F (p.1,p.2.2) → p.2.1=p.2.2}
  have hSep : domain ⊆ interior Sep := by
    rintro ⟨s,x,y⟩ ⟨hs,hx,hy⟩
    let u : unitInterval := ⟨s,hs⟩
    by_cases hxy : x=y
    · subst y
      obtain ⟨L,δ,ε,hδ,hε,hL⟩ := exists_robust_positive_original_endpoint_velocity
        (fun z => F (s,z)) (hSlice s) x (hReg u x hx)
      have hPos : 0 < L (D (s,x)) := by
        apply hL x (mem_ball_self hδ) (D (s,x))
        simp only [D,sub_self,norm_zero]
        exact hε.le
      have hOp : IsOpen {p : ℝ × ℝ | 0 < L (D p)} := isOpen_lt continuous_const (L.continuous.comp hD)
      obtain ⟨d,hd,hBall⟩ := Metric.isOpen_iff.mp hOp (s,x) hPos
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (ball_mem_nhds (s,x,x) hd)
      rintro ⟨t,z,w⟩ hp
      have hDist₁ : dist t s < d := by
        exact lt_of_le_of_lt (le_max_left _ _) (by simpa only [mem_ball,Prod.dist_eq] using hp)
      have hDist₂ : dist z x < d := by
        exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
          (by simpa only [mem_ball,Prod.dist_eq] using hp)
      have hDist₃ : dist w x < d := by
        exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
          (by simpa only [mem_ball,Prod.dist_eq] using hp)
      have hMonotone : StrictMonoOn (L ∘ (fun r => F (t,r))) (ball x d) := by
        apply strictMonoOn_of_deriv_pos (convex_ball x d)
          (L.continuous.comp (hSlice t).continuous).continuousOn
        intro r hr
        have he := (L.hasFDerivAt.comp_hasDerivAt r ((hSlice t).differentiable (by simp) r).hasDerivAt).deriv
        rw [he]
        have hb : (t,r) ∈ ball (s,x) d := by
          rw [mem_ball,Prod.dist_eq,max_lt_iff]
          exact ⟨hDist₁,mem_ball.mp (interior_subset hr)⟩
        exact hBall hb
      change F (t,z)=F (t,w) → z=w
      intro he
      exact hMonotone.injOn (mem_ball.mpr hDist₂) (mem_ball.mpr hDist₃) (congrArg L he)
    · have h₁ : Continuous (fun p : ℝ × ℝ × ℝ => F (p.1,p.2.1)) :=
        hF.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have h₂ : Continuous (fun p : ℝ × ℝ × ℝ => F (p.1,p.2.2)) :=
        hF.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have hOp := isOpen_ne_fun h₁ h₂
      have hMem : (s,x,y) ∈ {p : ℝ × ℝ × ℝ | F (p.1,p.2.1) ≠ F (p.1,p.2.2)} :=
        fun h => hxy (hInj u hx hy h)
      apply mem_interior_iff_mem_nhds.mpr
      exact Filter.mem_of_superset (hOp.mem_nhds hMem) (fun _ hn he => (hn he).elim)
  let G : Set (ℝ × ℝ × ℝ) := interior Sep ∩
    {p | D (p.1,p.2.1) ≠ 0} ∩ {p | F (p.1,p.2.1) ∈ U} ∩ {p | F (1,p.2.1) ∈ Z}
  have hxCont : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hxProj : Continuous (fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)) := continuous_fst.prodMk hxCont
  have hOpen : IsOpen G := (((isOpen_interior.inter (isOpen_ne_fun (hD.comp hxProj) continuous_const)).inter
    (hU.preimage (hF.continuous.comp hxProj))).inter
    (hZ.preimage (hF.continuous.comp (continuous_const.prodMk hxCont))))
  have hG : domain ⊆ G := by
    intro p hp
    let s : unitInterval := ⟨p.1,hp.1⟩
    exact ⟨⟨⟨hSep hp,hReg s _ hp.2.1⟩,hImage s hp.2.1⟩,hEnd hp.2.1⟩
  obtain ⟨δ,hδ,hThick⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_thickening_subset_open hOpen hG
  refine ⟨δ/2,half_pos hδ,fun η hη => ?_⟩
  have hMem (s : unitInterval) (x y : ℝ) (hx : x∈Icc (a-η) (b+η)) (hy : y∈Icc (a-η) (b+η)) :
      (s.val,x,y)∈G := by
    have hx' : x∈Icc (a-δ/2) (b+δ/2) := ⟨by linarith [hx.1,hη.2],by linarith [hx.2,hη.2]⟩
    have hy' : y∈Icc (a-δ/2) (b+δ/2) := ⟨by linarith [hy.1,hη.2],by linarith [hy.2,hη.2]⟩
    obtain ⟨hxJ,hdx⟩ := dist_clamp_lt_of_mem_wider_Icc hab hδ hx'
    obtain ⟨hyJ,hdy⟩ := dist_clamp_lt_of_mem_wider_Icc hab hδ hy'
    apply hThick
    refine mem_thickening_iff.mpr ⟨(s.val,min b (max a x),min b (max a y)),⟨s.prop,hxJ,hyJ⟩,?_⟩
    simp only [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hδ,hdx,hdy⟩
  exact ⟨fun s _ hx _ hy => interior_subset (hMem s _ _ hx hy).1.1.1,
    fun s x hx => (hMem s x x hx hx).1.1.2,
    fun s x hx => (hMem s x x hx hx).1.2,
    fun x hx => (hMem 1 x x hx hx).2⟩


end WP.Spectral.RelativeGeodesic

end UniformRegularArcCollarExtension

noncomputable section ActualRegularLiftTransport

/-! Endpoint transport keeps the exact smooth regular lifted curve. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Function Set Filter
open scoped ContDiff Manifold UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

private theorem regularLift_coverSmooth (A : CompactCutIsotopy Γ C)
    (t : unitInterval) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (fun z : ℍ => A.coverLift (t, z)) := by
  intro z
  let a := A.coverLift (t, z)
  let l := OrbitSurface.localInverse Γ a
  have ha : a ∈ l.target :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
  have hq : OrbitSurface.projection Γ a ∈ l.source := by
    simpa only [l, OrbitSurface.localInverse_symm] using l.map_target ha
  have hP : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (OrbitSurface.projection Γ) :=
    fun x => (real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ x)).of_le le_top
  have hComp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (fun x : ℍ => A.map t.val (OrbitSurface.projection Γ x)) :=
    A.smooth.comp (contMDiff_const.prodMk hP)
  have hl := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ a hq)).of_le
    (show (⊤ : ℕ∞) ≤ ω from le_top)
  have hAt : OrbitSurface.projection Γ a =
      A.map t.val (OrbitSurface.projection Γ z) := A.coverLift_projected t z
  rw [hAt] at hl
  apply (hl.comp z (hComp z)).congr_of_eventuallyEq
  have hNear : ∀ᶠ x in 𝓝 z, A.coverLift (t, x) ∈ l.target :=
    (A.coverLift.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
      (l.open_target.mem_nhds ha)
  filter_upwards [hNear] with x hx
  change A.coverLift (t, x) = l (A.map t.val (OrbitSurface.projection Γ x))
  rw [← A.coverLift_projected]
  simpa only [l, OrbitSurface.localInverse_symm] using (l.right_inv hx).symm

private theorem regularLift_coverSmooth_plane (A : CompactCutIsotopy Γ C)
    (t : unitInterval) (z : ℍ) :
    ContDiffAt ℝ ∞ (fun w : ℂ => (A.coverLift (t, UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) := by
  have hCoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) ((↑) : ℍ → ℂ) :=
    fun h => (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe h)).of_le le_top
  have hz := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex z.im_pos)).of_le
    (show (⊤ : ℕ∞) ≤ ω from le_top)
  exact ((hCoe.comp (regularLift_coverSmooth A t)).contMDiffAt.comp (z : ℂ) hz).contDiffAt

/-- The endpoint cover lift of an actual cut motion preserves the
smoothness of the original real-parametrized lifted path. -/
theorem CompactCutIsotopy.smooth_endpoint_coverLift (A : CompactCutIsotopy Γ C)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) :
    ContDiff ℝ ∞ (fun x => (A.coverLift (1, q x) : ℂ)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
    (regularLift_coverSmooth_plane A 1 (q x)).comp x hq.contDiffAt

/-- Any exact terminal lifted motion preserves the smooth regular
parametrized curve and injectivity of its projection on a given set of
parameter values. Reversal of the actual lifted motion supplies the
inverse used to preserve regularity. -/
theorem CompactCutIsotopy.regular_endpoint_coverLift (A : CompactCutIsotopy Γ C)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x ≠ 0) :
    let p (x : ℝ) := A.coverLift (1,q x)
    ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧
    (∀ x, deriv (fun y => (p y : ℂ)) x ≠ 0) ∧
    ∀ S : Set ℝ, InjOn (OrbitSurface.projection Γ ∘ q) S →
      InjOn (OrbitSurface.projection Γ ∘ p) S := by
  let p (x : ℝ) := A.coverLift (1,q x)
  dsimp only
  have hp : ContDiff ℝ ∞ (fun x => (p x : ℂ)) := A.smooth_endpoint_coverLift q hq
  refine ⟨hp,?_,?_⟩
  · intro x hzero
    let B := A.reversedAtEndpoint
    let f (z : ℂ) := (B.coverLift (1, UpperHalfPlane.ofComplex z) : ℂ)
    have hBack : f ∘ (fun y => (p y : ℂ)) = fun y => (q y : ℂ) := by
      funext y
      dsimp only [f,Function.comp_def,p]
      rw [UpperHalfPlane.ofComplex_apply,A.coverLift_reversedAtEndpoint,
        unitInterval.symm_one,A.coverLift_zero]
    have hDf := (regularLift_coverSmooth_plane B 1 (p x)).differentiableAt (by simp)
    have hChain := (hDf.hasFDerivAt.comp_hasDerivAt x
      (hp.differentiable (by simp) x).hasDerivAt).deriv
    rw [hBack,hzero,map_zero] at hChain
    exact hReg x hChain
  · intro S hS x hx y hy he
    apply hS hx hy
    apply (A.map ((1 : unitInterval) : ℝ)).injective
    exact (A.coverLift_projected 1 (q x)).symm.trans
      (he.trans (A.coverLift_projected 1 (q y)))


end WP.Spectral.RelativeGeodesic

end ActualRegularLiftTransport

noncomputable section ActualFermiChartPreparationInnerSupport

/-! Realize a relatively supported C1 perturbation in the physical
Fermi chart using the original cut and covering motion. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- The prescribed rounded input need only satisfy an actual C1 bound
in the given smooth chart. The support and original lifted parameter are
the ones used by the old cut. -/
theorem exists_actual_cut_motion_to_C1_close_chart_arc_with_inner_support
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (e : ℍ ≃ₜ ℂ) (heInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (heq : ContDiff ℝ ∞ (e ∘ q)) {a b A B : ℝ}
    (hAB : Icc a b ⊆ Icc A B)
    (hSimple : InjOn q (Icc A B))
    (hReg : ∀ t ∈ Icc A B, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hQ : q '' Icc A B ⊆ V) (hQW : q '' Icc a b ⊆ W)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    ∃ η > (0 : ℝ), ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g →
      EqOn g (e ∘ q) (Icc a b)ᶜ →
      (∀ x ∈ Icc a b, ‖g x - e (q x)‖ ≤ η ∧ ‖deriv g x - deriv (e ∘ q) x‖ ≤ η) →
      ∃ motion : CompactCutIsotopy Γ C,
        (∀ (t : unitInterval) x, x ∉ OrbitSurface.projection Γ '' W → motion.map t.val x = x) ∧
        (∀ x ∈ Icc A B, motion.coverLift (1,q x) = e.symm (g x)) ∧
        ∀ (t : unitInterval) z, z ∈ fixed → motion.coverLift (t,z) = z := by
  obtain ⟨ε,hε,hMotion⟩ := exists_actual_compact_cut_motion_of_C1_close_arc_with_inner_support
    V W hV hW hInj hInside q hq hAB hSimple hReg hQ hQW fixed hFixed
  let u := e ∘ q
  let E (z : ℂ) := (e.symm z : ℂ)
  have hEU : E ∘ u = fun x => (q x : ℂ) := by funext x; simp [E,u]
  obtain ⟨η,hη,hEst⟩ := exists_small_chart_error_of_C1_close E u heq
    univ isOpen_univ (fun z _ => heInv.contDiffAt (x := z)) (subset_univ _) hε
  refine ⟨η,hη,?_⟩
  intro g hg hOut hNear
  let σ (x : ℝ) := e.symm (g x)
  have hσSmooth : ContDiff ℝ ∞ (fun x => (σ x : ℂ)) := heInv.comp hg
  have hσOut : EqOn σ q (Icc a b)ᶜ := by
    intro x hx
    dsimp only [σ]
    have he : g x = u x := hOut hx
    rw [he]
    exact e.symm_apply_apply _
  obtain ⟨_,_,hBound⟩ := hEst g hg hOut hNear
  have hNorm (x : ℝ) :
      ‖(σ x : ℂ)-(q x : ℂ)‖ ≤ ε ∧
        ‖deriv (fun t => (σ t : ℂ)) x - deriv (fun t => (q t : ℂ)) x‖ ≤ ε := by
    have he : (fun y => E (g y)-E (u y)) = (fun y => (σ y : ℂ)) - fun y => (q y : ℂ) := by
      funext y
      change E (g y) - (E ∘ u) y = _
      rw [hEU]
      rfl
    have h := hBound x
    change ‖(fun y => E (g y)-E (u y)) x‖ ≤ ε ∧
      ‖deriv (fun y => E (g y)-E (u y)) x‖ ≤ ε at h
    rw [he] at h
    have hDeriv :=
      (HasDerivAt.sub (hσSmooth.differentiable (by simp) x).hasDerivAt
        (hq.differentiable (by simp) x).hasDerivAt).deriv
    rw [hDeriv] at h
    exact h
  exact hMotion σ hσSmooth hσOut (fun x _ => hNorm x)


/-- The prescribed rounded input need only satisfy an actual C1 bound
in its own Fermi chart. The support and original lifted parameter are
the ones used by the old cut. -/
theorem exists_actual_cut_motion_to_C1_close_fermi_chart_arc_with_inner_support
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) {a b A B : ℝ}
    (hAB : Icc a b ⊆ Icc A B)
    (hSimple : InjOn q (Icc A B))
    (hReg : ∀ t ∈ Icc A B, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hQ : q '' Icc A B ⊆ V) (hQW : q '' Icc a b ⊆ W)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    let e := originalFermiSecantChart frame
    ∃ η > (0 : ℝ), ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g →
      EqOn g (e ∘ q) (Icc a b)ᶜ →
      (∀ x ∈ Icc a b, ‖g x - e (q x)‖ ≤ η ∧ ‖deriv g x - deriv (e ∘ q) x‖ ≤ η) →
      ∃ motion : CompactCutIsotopy Γ C,
        (∀ (t : unitInterval) x, x ∉ OrbitSurface.projection Γ '' W → motion.map t.val x = x) ∧
        (∀ x ∈ Icc A B, motion.coverLift (1,q x) = e.symm (g x)) ∧
        ∀ (t : unitInterval) z, z ∈ fixed → motion.coverLift (t,z) = z := by
  exact exists_actual_cut_motion_to_C1_close_chart_arc_with_inner_support V W hV hW hInj hInside
    (originalFermiSecantChart frame) (originalFermiSecantChart_contDiff_inverse frame)
    q hq (originalFermiSecantChart_contDiff_curve frame q hq) hAB hSimple hReg hQ hQW fixed hFixed

end WP.Spectral.RelativeGeodesic

end ActualFermiChartPreparationInnerSupport

noncomputable section ActualFermiFamilyInnerSupport

/-! The original physical Fermi chart turns a smooth regular family of
plane arcs into a supported motion of the same original cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Function Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.FilledWeightCocycle

namespace WP.Spectral.RelativeGeodesic

/-- The real Fermi chart is smooth around each actual upper-half-plane point. -/
theorem originalFermiSecantChart_contDiffAt_upper
    (frame : SL(2, ℝ)) (z : ℍ) :
    ContDiffAt ℝ ∞ (fun w : ℂ => originalFermiSecantChart frame (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  let U (w : ℂ) := UpperHalfPlane.ofComplex w
  have hId : (fun w : ℂ => (U w : ℂ)) =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [show U w = (⟨w, hw⟩ : ℍ) from UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    rfl
  have hU : ContDiffAt ℝ ∞ (fun w : ℂ => (U w : ℂ)) (z : ℂ) :=
    contDiffAt_id.congr_of_eventuallyEq hId
  let Q (w : ℂ) := frame⁻¹ • U w
  have ha : AnalyticAt ℂ (mobiusComplex frame⁻¹) (U (z : ℂ) : ℂ) :=
    UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ frame⁻¹) (by simp) (U z)
  have hA : ContDiffAt ℂ ∞ (mobiusComplex frame⁻¹) (U (z : ℂ) : ℂ) := ha.contDiffAt
  have hQ : ContDiffAt ℝ ∞ (fun w : ℂ => (Q w : ℂ)) (z : ℂ) := by
    simpa only [Function.comp_def, Q, mobiusComplex, UpperHalfPlane.ofComplex_apply] using
      (hA.restrict_scalars ℝ).comp (z : ℂ) hU
  have hRe := Complex.reCLM.contDiff.contDiffAt.comp (z : ℂ) hQ
  have hIm := Complex.imCLM.contDiff.contDiffAt.comp (z : ℂ) hQ
  let r (t : ℂ) := (fermiCoordinates (Q t)).1
  let s (t : ℂ) := (fermiCoordinates (Q t)).2
  have hr : ContDiffAt ℝ ∞ r (z : ℂ) :=
    Real.contDiff_arsinh.contDiffAt.comp (z : ℂ) (hRe.div hIm (Q z).im_ne_zero)
  have hs : ContDiffAt ℝ ∞ s (z : ℂ) :=
    (hIm.log (Q z).im_ne_zero).add
      ((Real.contDiff_cosh.contDiffAt.comp (z : ℂ) hr).log (Real.cosh_pos (r z)).ne')
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (z : ℂ) (hs.prodMk hr)

private theorem actualSmoothChart_preserves_nonzero_velocity
    (e : ℍ ≃ₜ ℂ) (hInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (hFwd : ∀ z : ℍ, ContDiffAt ℝ ∞ (fun w : ℂ => e (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (p : ℝ → ℂ) {t : ℝ}
    (hp : ContDiffAt ℝ ∞ p t) (h : deriv p t ≠ 0) :
    deriv (fun x => (e.symm (p x) : ℂ)) t ≠ 0 := by
  let q (x : ℝ) := ((e.symm (p x) : ℍ) : ℂ)
  have hq : ContDiffAt ℝ ∞ q t :=
    hInv.contDiffAt.comp t hp
  let G (z : ℂ) := e (UpperHalfPlane.ofComplex z)
  have hG : ContDiffAt ℝ ∞ G (q t) :=
    hFwd (e.symm (p t))
  have hEq : G ∘ q = p := by
    funext x
    change e (UpperHalfPlane.ofComplex (q x)) = p x
    rw [show UpperHalfPlane.ofComplex (q x) = e.symm (p x) from UpperHalfPlane.ofComplex_apply _]
    exact e.apply_symm_apply _
  intro hz
  have hDeriv := ((hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hq.differentiableAt (by simp)).hasDerivAt).deriv
  rw [hEq, hz, map_zero] at hDeriv
  exact h hDeriv

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- The original upper-half-plane lift of a jointly smooth physical
family in the given smooth chart is realized at its endpoint on the larger time window by an actual
cut motion supported in the chosen inner sheet. -/
theorem exists_actual_cut_motion_of_smooth_plane_arc_family_in_chart_with_inner_support
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (e : ℍ ≃ₜ ℂ) (hInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (hFwd : ∀ z : ℍ, ContDiffAt ℝ ∞ (fun w : ℂ => e (UpperHalfPlane.ofComplex w)) (z : ℂ))
    {a b A B : ℝ}
    (hAB : Icc a b ⊆ Icc A B)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hSimple : ∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc A B))
    (hReg : ∀ s : unitInterval, ∀ x ∈ Icc A B, deriv (fun y => F (s.val, y)) x ≠ 0)
    (hQ : ∀ s : unitInterval, ∀ x ∈ Icc A B, F (s.val, x) ∈ e '' V)
    (hQW : ∀ s : unitInterval, ∀ x ∈ Icc a b, F (s.val,x) ∈ e '' W)
    (hSame : ∀ s : unitInterval, EqOn (fun x => F (s.val, x)) (fun x => F (0, x)) (Icc a b)ᶜ)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    ∃ motion : CompactCutIsotopy Γ C,
      (∀ (t : unitInterval) x, x ∉ OrbitSurface.projection Γ '' W → motion.map t.val x = x) ∧
      (∀ x ∈ Icc A B, motion.coverLift (1, e.symm (F (0, x))) = e.symm (F (1, x))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → motion.coverLift (t, z) = z := by
  let q (s : unitInterval) (x : ℝ) := e.symm (F (s.val, x))
  let G (p : ℝ × ℝ) : ℂ := (e.symm (F p) : ℂ)
  have hG : ContDiff ℝ ∞ G := hInv.comp hF
  have hSmooth (s : unitInterval) : ContDiff ℝ ∞ (fun x => (q s x : ℂ)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  have hFibre (s : ℝ) (x : ℝ) :
      deriv (fun y => G (s, y)) x = fderiv ℝ G (s, x) (0, 1) := by
    have hPair : HasDerivAt (fun y : ℝ => (s,y)) (0,1) x := by
      exact (hasDerivAt_const x s).prodMk (hasDerivAt_id x)
    have hg := ((hG.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt x hPair).deriv
    exact hg
  have hEval : Continuous (fun p : ℝ × ℝ => fderiv ℝ G p (0,1)) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hin (s : unitInterval) : q s '' Icc A B ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y, hy, he⟩ := hQ s x hx
    change e.symm (F (s.val, x)) ∈ V
    rwa [← he, e.symm_apply_apply]
  have hinW (s : unitInterval) : q s '' Icc a b ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hQW s x hx
    change e.symm (F (s.val,x)) ∈ W
    rwa [←he,e.symm_apply_apply]
  have hDerivCont : Continuous (fun p : unitInterval × Icc A B => deriv (fun x => (q p.1 x : ℂ)) p.2) := by
    have hEq : (fun p : unitInterval × Icc A B => deriv (fun x => (q p.1 x : ℂ)) p.2) =
        fun p => fderiv ℝ G (p.1.val, p.2.val) (0,1) :=
      funext fun p => hFibre p.1.val p.2.val
    rw [hEq]
    exact hEval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hValueCont : Continuous (fun p : unitInterval × Icc A B => (q p.1 p.2 : ℂ)) :=
    hG.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact exists_actual_cut_motion_of_regular_arc_family_with_inner_support V W hV hW hInj hInside hAB q hSmooth
    (fun s x hx y hy he => hSimple s hx hy (e.symm.injective he))
    (fun s x hx => actualSmoothChart_preserves_nonzero_velocity e hInv hFwd (fun y => F (s.val, y))
      ((hF.comp (contDiff_const.prodMk contDiff_id)).contDiffAt (x := x)) (hReg s x hx))
    hin hinW (fun s x hx => congrArg e.symm (hSame s hx)) hValueCont hDerivCont fixed hFixed


/-- The original upper-half-plane lift of a jointly smooth physical
Fermi-plane family is realized at its endpoint on the larger time window by an actual
cut motion supported in the chosen inner sheet. -/
theorem exists_actual_cut_motion_of_smooth_fermi_plane_arc_family_with_inner_support
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) {a b A B : ℝ}
    (hAB : Icc a b ⊆ Icc A B)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hSimple : ∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc A B))
    (hReg : ∀ s : unitInterval, ∀ x ∈ Icc A B, deriv (fun y => F (s.val, y)) x ≠ 0)
    (hQ : ∀ s : unitInterval, ∀ x ∈ Icc A B, F (s.val, x) ∈ originalFermiSecantChart frame '' V)
    (hQW : ∀ s : unitInterval, ∀ x ∈ Icc a b, F (s.val,x) ∈ originalFermiSecantChart frame '' W)
    (hSame : ∀ s : unitInterval, EqOn (fun x => F (s.val, x)) (fun x => F (0, x)) (Icc a b)ᶜ)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    let e := originalFermiSecantChart frame
    ∃ motion : CompactCutIsotopy Γ C,
      (∀ (t : unitInterval) x, x ∉ OrbitSurface.projection Γ '' W → motion.map t.val x = x) ∧
      (∀ x ∈ Icc A B, motion.coverLift (1, e.symm (F (0, x))) = e.symm (F (1, x))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → motion.coverLift (t, z) = z :=
  exists_actual_cut_motion_of_smooth_plane_arc_family_in_chart_with_inner_support
    V W hV hW hInj hInside (originalFermiSecantChart frame)
    (originalFermiSecantChart_contDiff_inverse frame) (originalFermiSecantChart_contDiffAt_upper frame)
    hAB F hF hSimple hReg hQ hQW hSame fixed hFixed

end WP.Spectral.RelativeGeodesic

end ActualFermiFamilyInnerSupport

noncomputable section ActualPeriodicRailReturnFamily

/-! An original lifted returned family with a genuine inner support
gives exact removal of two crossings on the full original period. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- A genuine regular rail-escape family with unchanged exterior
margins reduces the original full-period physical crossing count by
two. The entire lifted image keeps its original deck law. -/
theorem exists_supported_periodic_rail_crossing_removal_of_arc_family
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W)
    (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) {a b A B u v : ℝ}
    (hAB : Icc a b ⊆ Icc A B) (huv : u<v) (hShort : B<A+1)
    (q : unitInterval → ℝ → ℍ) (γ : Γ) (hDeck : ∀ x, q 0 (x+1)=γ • q 0 x)
    (hq : ∀ s, ContDiff ℝ ∞ (fun x => (q s x : ℂ)))
    (hOriginalReg : ∀ x, deriv (fun y => (q 0 y : ℂ)) x ≠ 0)
    (hOriginalSimple : InjOn (OrbitSurface.projection Γ ∘ q 0) (Ico (0 : ℝ) 1))
    (hSimple : ∀ s, InjOn (q s) (Icc A B))
    (hReg : ∀ s, ∀ x ∈ Icc A B, deriv (fun t => (q s t : ℂ)) x ≠ 0)
    (hQ : ∀ s, q s '' Icc A B ⊆ V) (hQW : ∀ s, q s '' Icc a b ⊆ W)
    (hSame : ∀ s, EqOn (q s) (q 0) (Icc a b)ᶜ)
    (hValue : Continuous (fun p : unitInterval × Icc A B => (q p.1 p.2 : ℂ)))
    (hDeriv : Continuous (fun p : unitInterval × Icc A B => deriv (fun x => (q p.1 x : ℂ)) p.2))
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W))
    (rail : Set (OrbitSurface Γ)) :
    let π := OrbitSurface.projection Γ
    let E := (π ∘ q 0) ⁻¹' rail
    Disjoint (π '' W) ((π ∘ q 0) '' Icc B (A+1)) →
    (Ico (0 : ℝ) 1 ∩ E).Finite → E ∩ Icc A B = {u,v} →
    (∀ x ∈ Icc A B, π (q 1 x) ∉ rail) →
    ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      (∀ x : ℝ, p x=M.coverLift (1,q 0 x)) ∧
      (∀ x : ℝ, p (x+1)=γ • p x) ∧
      ContDiff ℝ ∞ (fun y => (p y : ℂ)) ∧
      (∀ x, deriv (fun y => (p y : ℂ)) x ≠ 0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
      (∀ x ∈ Icc A B, p x=q 1 x) ∧
      (∀ x, π (q 0 x) ∉ π '' W → p x=q 0 x) ∧
      (∀ x ∈ Icc B (A+1), p x=q 0 x) ∧
      (∀ t : unitInterval, ∀ z ∈ fixed, M.coverLift (t,z)=z) ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).Finite ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).ncard+2=(Ico (0 : ℝ) 1 ∩ E).ncard := by
  let π := OrbitSurface.projection Γ
  let E := (π ∘ q 0) ⁻¹' rail
  let e := originalFermiSecantChart frame
  dsimp only
  intro hRemote hFinite hOld hAvoid
  obtain ⟨M,hMSup,hMove,hKeep⟩ := exists_actual_cut_motion_of_regular_arc_family_with_inner_support
    V W hV hW hInj hInside hAB q hq hSimple hReg hQ hQW hSame hValue hDeriv fixed hFixed
  let p (x : ℝ) := M.coverLift (1,q 0 x)
  have hPD (x : ℝ) : p (x+1)=γ • p x := by
    dsimp only [p]
    rw [hDeck x,M.coverLift_smul]
  have hPer : Periodic (π ∘ q 0) 1 := by
    intro x
    change π (q 0 (x+1)) = π (q 0 x)
    rw [hDeck x]
    exact OrbitSurface.projection_smul Γ γ (q 0 x)
  let F (z : ℝ × ℝ) := e (q (Set.projIcc 0 1 zero_le_one z.1) z.2)
  have hF₀ (x : ℝ) : e.symm (F (0,x))=q 0 x := by
    simp only [F,Set.projIcc_left,e.symm_apply_apply]
    rfl
  have hF₁ (x : ℝ) : e.symm (F (1,x))=q 1 x := by
    simp only [F,Set.projIcc_right,e.symm_apply_apply]
    rfl
  obtain ⟨hFin',hCount⟩ := ncard_actual_fermi_rail_crossings_after_cut_motion
    W frame (q 0) hPer rail huv hShort M F (fun x hx => hMSup 1 x hx) hRemote
    hFinite hOld (fun x _ => congrArg π (hF₀ x))
    (fun x hx => by rw [hF₀,hF₁,hMove x hx])
    (fun x hx => by rw [hF₁]; exact hAvoid x hx)
  have hP : π ∘ p = M.map 1 ∘ π ∘ q 0 := funext fun x => M.coverLift_projected 1 (q 0 x)
  have hOutside (x : ℝ) (hx : π (q 0 x) ∉ π '' W) : p x=q 0 x :=
    M.coverLift_eq_self_of_projected_fixed (q 0 x) (fun t => hMSup t _ hx) 1
  obtain ⟨hPC,hPR,hPS⟩ := M.regular_endpoint_coverLift (q 0) (hq 0) hOriginalReg
  refine ⟨M,p,fun _ => rfl,hPD,hPC,hPR,hPS _ hOriginalSimple,hMove,hOutside,?_,hKeep,?_,?_⟩
  · intro x hx
    exact hOutside x (fun h => disjoint_left.mp hRemote h (mem_image_of_mem (π ∘ q 0) hx))
  · change (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).Finite
    rwa [hP]
  · change (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).ncard+2=(Ico (0 : ℝ) 1 ∩ E).ncard
    rwa [hP]


end WP.Spectral.RelativeGeodesic

end ActualPeriodicRailReturnFamily

noncomputable section ActualPeriodicFermiReturnPreparation

/-! The exact original returning curve reaches the strict avoided side
of the physical rail on its original period. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Prepare and move the original regular return in a smooth physical sheet. -/
theorem exists_actual_periodic_cut_motion_to_smoothed_return_in_chart
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W)
    (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (e : ℍ ≃ₜ ℂ) (hInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (hFwd : ∀ z : ℍ, ContDiffAt ℝ ∞ (fun w : ℂ => e (UpperHalfPlane.ofComplex w)) (z : ℂ)) (q : ℝ → ℍ) (γ : Γ) (hDeck : ∀ x, q (x+1)=γ • q x)
    (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    (heq : ContDiff ℝ ∞ (e ∘ q))
    {a b A B u v : ℝ} (hAB : Icc a b ⊆ Icc A B) (huv : u<v) (hShort : B<A+1)
    (hSimple : InjOn q (Icc A B))
    (hProjSimple : InjOn (OrbitSurface.projection Γ ∘ q) (Ico (0 : ℝ) 1))
    (hQ : q '' Icc A B ⊆ V) (hQW : q '' Icc a b ⊆ W)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W))
    (rail : Set (OrbitSurface Γ)) (L : ℂ →L[ℝ] ℝ) (r : ℝ) :
    let π := OrbitSurface.projection Γ
    let E := (π ∘ q) ⁻¹' rail
    (∀ z ∈ V, π z ∈ rail → L (e z)=r) →
    Disjoint (π '' W) ((π ∘ q) '' Icc B (A+1)) →
    (Ico (0 : ℝ) 1 ∩ E).Finite → E ∩ Icc A B = {u,v} →
    ∃ η > (0 : ℝ), ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F →
      (∀ s x, x ∉ Icc a b → F (s,x)=e (q x)) →
      (∀ x ∈ Icc a b, ‖F (0,x)-e (q x)‖ ≤ η ∧
        ‖deriv (fun y => F (0,y)) x-deriv (e ∘ q) x‖ ≤ η) →
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) (Icc A B) ∧
        (∀ x ∈ Icc A B, deriv (fun y => F (s.val,y)) x≠0) ∧
        (∀ x ∈ Icc A B, F (s.val,x) ∈ e '' V) ∧
        (∀ x ∈ Icc a b, F (s.val,x) ∈ e '' W)) →
      (∀ x ∈ Icc A B, L (F (1,x))<r) →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=γ • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ x ∈ Icc A B, p x=e.symm (F (1,x))) ∧
        (∀ x ∈ Icc B (A+1), p x=q x) ∧
        (∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z)=z) ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).ncard+2=(Ico (0 : ℝ) 1 ∩ E).ncard := by
  let π := OrbitSurface.projection Γ
  let E := (π ∘ q) ⁻¹' rail
  dsimp only
  intro hRail hRemote hFinite hOld
  obtain ⟨η,hη,hPrep⟩ := exists_actual_cut_motion_to_C1_close_chart_arc_with_inner_support
    V W hV hW hInj hInside e hInv q hq heq hAB hSimple (fun x _ => hReg x) hQ hQW fixed hFixed
  refine ⟨η,hη,?_⟩
  intro F hF hOuter hNear hSafe hStrict
  have hF₀ : ContDiff ℝ ∞ (fun x => F (0,x)) := hF.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨M₀,hS₀,hMove₀,hKeep₀⟩ := hPrep (fun x => F (0,x)) hF₀ (fun x hx => hOuter 0 x hx) hNear
  obtain ⟨M₁,hS₁,hMove₁,hKeep₁⟩ := exists_actual_cut_motion_of_smooth_plane_arc_family_in_chart_with_inner_support
    V W hV hW hInj hInside e hInv hFwd hAB F hF (fun s => (hSafe s).1) (fun s => (hSafe s).2.1)
    (fun s => (hSafe s).2.2.1) (fun s => (hSafe s).2.2.2)
    (fun s x hx => (hOuter s.val x hx).trans (hOuter 0 x hx).symm) fixed hFixed
  let M := M₀.followedBy M₁
  have hS (t : unitInterval) (z : OrbitSurface Γ) (hz : z ∉ π '' W) : M.map t.val z=z := by
    change M₁.map t.val (M₀.map t.val z)=z
    rw [hS₀ t z hz,hS₁ t z hz]
  let p (x : ℝ) := M.coverLift (1,q x)
  have hMove (x : ℝ) (hx : x ∈ Icc A B) : p x=e.symm (F (1,x)) := by
    dsimp only [p,M]
    rw [M₀.coverLift_followedBy,hMove₀ x hx,hMove₁ x hx]
  have hFix (t : unitInterval) (z : ℍ) (hz : z ∈ fixed) : M.coverLift (t,z)=z := by
    dsimp only [M]
    rw [M₀.coverLift_followedBy,hKeep₀ t z hz,hKeep₁ t z hz]
  have hPer : Periodic (π ∘ q) 1 := by
    intro x
    change π (q (x+1))=π (q x)
    rw [hDeck x]
    exact OrbitSurface.projection_smul Γ γ (q x)
  have hEndProj (x : ℝ) (hx : x∈Icc A B) : π (e.symm (F (1,x))) ∉ rail :=
    not_mem_actual_projected_rail_of_chart_strict_side V e rail L r hRail (F (1,x))
      ((hSafe 1).2.2.1 x hx) (hStrict x hx)
  let G (z : ℝ × ℝ) := e (q z.2) + Real.smoothTransition z.1 • (F z - e (q z.2))
  have hG₀ (x : ℝ) : e.symm (G (0,x))=q x := by
    have he : Real.smoothTransition 0=0 := Real.smoothTransition.zero_of_nonpos le_rfl
    simp only [G,he,zero_smul,add_zero,e.symm_apply_apply]
  have hG₁ (x : ℝ) : e.symm (G (1,x))=e.symm (F (1,x)) := by
    have he : Real.smoothTransition 1=1 := Real.smoothTransition.one_of_one_le le_rfl
    dsimp only [G]
    rw [he,one_smul,add_comm,sub_add_cancel]
  obtain ⟨hNew,hCount⟩ := ncard_actual_rail_crossings_after_charted_cut_motion W e q hPer rail huv hShort
    M G (hS 1) hRemote hFinite hOld
    (fun x _ => congrArg π (hG₀ x)) (fun x hx => by rw [hG₀,hG₁]; exact hMove x hx)
    (fun x hx => by rw [hG₁]; exact hEndProj x hx)
  have hpProj : π ∘ p = M.map 1 ∘ π ∘ q := funext fun x => M.coverLift_projected 1 (q x)
  have hpDeck (x : ℝ) : p (x+1)=γ • p x := by
    dsimp only [p]
    rw [hDeck,M.coverLift_smul]
  have hpOuter (x : ℝ) (hx : x∈Icc B (A+1)) : p x=q x := by
    have ho : π (q x) ∉ π '' W := fun h => disjoint_left.mp hRemote h (mem_image_of_mem (π ∘ q) hx)
    exact M.coverLift_eq_self_of_projected_fixed (q x) (fun t => hS t _ ho) 1
  obtain ⟨hpC,hpR,hpSimple⟩ := M.regular_endpoint_coverLift q hq hReg
  refine ⟨M,p,fun _ => rfl,hpDeck,hpC,hpR,hpSimple _ hProjSimple,hMove,hpOuter,hFix,?_,?_⟩
  · change (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).Finite
    rwa [hpProj]
  · change (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).ncard+2=(Ico (0 : ℝ) 1 ∩ E).ncard
    rwa [hpProj]

/-- Lift both the small preparation from the original curve and its
strictly escaped smooth phase in the same thin support. On the whole
original period exactly the two physical intersections disappear. -/
theorem exists_actual_periodic_cut_motion_to_smoothed_fermi_return
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W)
    (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (q : ℝ → ℍ) (γ : Γ) (hDeck : ∀ x, q (x+1)=γ • q x)
    (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    {a b A B u v : ℝ} (hAB : Icc a b ⊆ Icc A B) (huv : u<v) (hShort : B<A+1)
    (hSimple : InjOn q (Icc A B))
    (hProjSimple : InjOn (OrbitSurface.projection Γ ∘ q) (Ico (0 : ℝ) 1))
    (hQ : q '' Icc A B ⊆ V) (hQW : q '' Icc a b ⊆ W)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W))
    (rail : Set (OrbitSurface Γ)) (L : ℂ →L[ℝ] ℝ) (r : ℝ) :
    let π := OrbitSurface.projection Γ
    let e := originalFermiSecantChart frame
    let E := (π ∘ q) ⁻¹' rail
    (∀ z ∈ V, π z ∈ rail → L (e z)=r) →
    Disjoint (π '' W) ((π ∘ q) '' Icc B (A+1)) →
    (Ico (0 : ℝ) 1 ∩ E).Finite → E ∩ Icc A B = {u,v} →
    ∃ η > (0 : ℝ), ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F →
      (∀ s x, x ∉ Icc a b → F (s,x)=e (q x)) →
      (∀ x ∈ Icc a b, ‖F (0,x)-e (q x)‖ ≤ η ∧
        ‖deriv (fun y => F (0,y)) x-deriv (e ∘ q) x‖ ≤ η) →
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) (Icc A B) ∧
        (∀ x ∈ Icc A B, deriv (fun y => F (s.val,y)) x≠0) ∧
        (∀ x ∈ Icc A B, F (s.val,x) ∈ e '' V) ∧
        (∀ x ∈ Icc a b, F (s.val,x) ∈ e '' W)) →
      (∀ x ∈ Icc A B, L (F (1,x))<r) →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=γ • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ x ∈ Icc A B, p x=e.symm (F (1,x))) ∧
        (∀ x ∈ Icc B (A+1), p x=q x) ∧
        (∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z)=z) ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).ncard+2=(Ico (0 : ℝ) 1 ∩ E).ncard :=
  exists_actual_periodic_cut_motion_to_smoothed_return_in_chart V W hV hW hInj hInside
    (originalFermiSecantChart frame) (originalFermiSecantChart_contDiff_inverse frame)
    (originalFermiSecantChart_contDiffAt_upper frame) q γ hDeck hq hReg (originalFermiSecantChart_contDiff_curve frame q hq)
    hAB huv hShort hSimple hProjSimple hQ hQW fixed hFixed rail L r


end WP.Spectral.RelativeGeodesic

end ActualPeriodicFermiReturnPreparation

noncomputable section OriginalPeriodicCrossingGerms

/-! The two removed crossings are the only local changes to the germs
at surviving crossings of the original physical curve. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open Filter Function Set
open scoped MatrixGroups UpperHalfPlane Topology
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The exact lifted germ of each surviving physical rail crossing is
unchanged. This holds in every original period, even when the active
short return straddled the original zero seam. -/
theorem eventuallyEq_of_surviving_periodic_rail_crossing
    (p q : ℝ → ℍ) (g : Γ)
    (hp : ∀ x, p (x+1)=g • p x) (hq : ∀ x, q (x+1)=g • q x)
    (rail : Set (OrbitSurface Γ)) {A B : ℝ}
    (hClear : ∀ x ∈ Icc A B, OrbitSurface.projection Γ (p x) ∉ rail)
    (hOuter : EqOn p q (Icc B (A+1)))
    (x : ℝ) (hx : OrbitSurface.projection Γ (p x) ∈ rail) :
    p =ᶠ[𝓝 x] q := by
  let π := OrbitSurface.projection Γ
  have hpPer : Periodic (π ∘ p) 1 := by
    intro y
    change π (p (y+1))=π (p y)
    rw [hp y]
    exact OrbitSurface.projection_smul Γ g (p y)
  have hEqPer : Periodic (fun y => p y=q y) 1 := by
    intro y
    change (p (y+1)=q (y+1)) = (p y=q y)
    rw [hp,hq]
    apply propext
    exact (MulAction.injective g).eq_iff
  let hOne : (0 : ℝ)<1 := zero_lt_one
  let y := toIcoMod hOne A x
  let n := toIcoDiv hOne A x
  have hY : y ∈ Ico A (A+1) := toIcoMod_mem_Ico hOne A x
  have hX : y + (n : ℝ) = x := by
    simpa only [y,n,zsmul_eq_mul,mul_one] using toIcoMod_add_toIcoDiv_zsmul hOne A x
  have he : (π ∘ p) x=(π ∘ p) y := by
    have h := (hpPer.zsmul n) y
    change (π ∘ p) (y+n • (1 : ℝ))=(π ∘ p) y at h
    simpa only [zsmul_eq_mul,mul_one,hX] using h
  have hBY : B<y := by
    by_contra! h
    have hy : π (p y)∈rail := by
      change (π ∘ p) y ∈ rail
      rw [←he]
      exact hx
    exact (hClear y ⟨hY.1,h⟩) hy
  have hxNear : x∈Ioo (B+(n:ℝ)) (A+1+(n:ℝ)) := by
    rw [←hX]
    exact ⟨by linarith only [hBY], by linarith only [hY.2]⟩
  filter_upwards [isOpen_Ioo.mem_nhds hxNear] with z hz
  have hZ : z-(n:ℝ) ∈ Icc B (A+1) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have h := (hEqPer.zsmul n) (z-(n:ℝ))
  change (p (z-(n:ℝ)+n • (1:ℝ))=q (z-(n:ℝ)+n • (1:ℝ))) =
    (p (z-(n:ℝ))=q (z-(n:ℝ))) at h
  rw [zsmul_eq_mul,mul_one,sub_add_cancel] at h
  change p z=q z
  rw [h]
  exact hOuter hZ


end WP.Spectral.RelativeGeodesic

end OriginalPeriodicCrossingGerms

noncomputable section ActualJointPeriodicPlacement

/-! Sequential genuine relative placements on an actual finite cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

open Function Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- A finite family can be placed one physical curve at a time. At each
step the local construction sees the whole *current* lifted family,
keeps all previously placed lifts fixed, and must preserve the family's
geometric validity. The composed motion has the original deck law on
all components and preserves disjointness of the original projections. -/
theorem exists_joint_actual_periodic_placement_of_relative_steps
    {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (q : ι → ℝ → ℍ) (deck : ι → Γ) (hDeck : ∀ i x, q i (x+1)=deck i • q i x)
    (Good : (ι → ℝ → ℍ) → Prop) (hGood : Good q)
    (Placed : ι → (ℝ → ℍ) → Prop)
    (hStep : ∀ F : Finset ι, F ⊆ I → ∀ i ∈ I, i ∉ F →
      ∀ p : ι → ℝ → ℍ, Good p → (∀ j ∈ F, Placed j (p j)) →
      (∀ j x, p j (x+1)=deck j • p j x) →
      ∃ B : CompactCutIsotopy Γ C,
        Good (fun j x => B.coverLift (1,p j x)) ∧
        Placed i (fun x => B.coverLift (1,p i x)) ∧
        ∀ j ∈ F, ∀ (t : unitInterval) x, B.coverLift (t,p j x)=p j x) :
    ∃ (A : CompactCutIsotopy Γ C) (p : ι → ℝ → ℍ),
      (∀ i x, p i x=A.coverLift (1,q i x)) ∧ Good p ∧
      (∀ i ∈ I, Placed i (p i)) ∧
      (∀ i x, p i (x+1)=deck i • p i x) ∧
      ∀ i j, Disjoint (range (OrbitSurface.projection Γ ∘ q i))
        (range (OrbitSurface.projection Γ ∘ q j)) →
        Disjoint (range (OrbitSurface.projection Γ ∘ p i))
          (range (OrbitSurface.projection Γ ∘ p j)) := by
  let π := OrbitSurface.projection Γ
  have hTransport (A : CompactCutIsotopy Γ C) (i : ι) (x : ℝ) :
      A.coverLift (1,q i (x+1))=deck i • A.coverLift (1,q i x) := by
    rw [hDeck,A.coverLift_smul]
  have hFinish : ∀ F : Finset ι, F ⊆ I → ∃ A : CompactCutIsotopy Γ C,
      Good (fun i x => A.coverLift (1,q i x)) ∧
      ∀ i ∈ F, Placed i (fun x => A.coverLift (1,q i x)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      let A : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
      have he : (fun i x => A.coverLift (1,q i x))=q := by
        funext i x
        exact A.coverLift_eq_self_of_projected_fixed (q i x) (fun _ => rfl) 1
      exact ⟨A,he.symm ▸ hGood,fun _ hi => by simp at hi⟩
    | insert i F hi ih =>
      intro hFI
      have hF : F ⊆ I := (Finset.subset_insert i F).trans hFI
      obtain ⟨A,hA,hPlacedA⟩ := ih hF
      let p (j : ι) (x : ℝ) := A.coverLift (1,q j x)
      obtain ⟨B,hB,hPlaceB,hKeep⟩ := hStep F hF i (hFI (Finset.mem_insert_self i F)) hi
        p hA hPlacedA (hTransport A)
      have he : (fun j x => (A.followedBy B).coverLift (1,q j x)) =
          fun j x => B.coverLift (1,p j x) := by
        funext j x
        exact A.coverLift_followedBy B 1 (q j x)
      refine ⟨A.followedBy B,he.symm ▸ hB,?_⟩
      intro j hj
      rw [congrFun he j]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hPlaceB
      have he' : (fun x => B.coverLift (1,p j x)) = p j := funext fun x => hKeep j hj 1 x
      rw [he']
      exact hPlacedA j hj
  obtain ⟨A,hA,hPlacedA⟩ := hFinish I Subset.rfl
  let p (j : ι) (x : ℝ) := A.coverLift (1,q j x)
  refine ⟨A,p,fun _ _ => rfl,hA,hPlacedA,hTransport A,?_⟩
  intro i j h
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have hEq : π (q j y)=π (q i x) := by
    apply (A.map ((1 : unitInterval) : ℝ)).injective
    change π (p j y)=π (p i x) at he
    exact (A.coverLift_projected 1 (q j y)).symm.trans
      (he.trans (A.coverLift_projected 1 (q i x)))
  exact disjoint_left.mp h ⟨x,rfl⟩ ⟨y,hEq⟩


end WP.Spectral.RelativeGeodesic

end ActualJointPeriodicPlacement
