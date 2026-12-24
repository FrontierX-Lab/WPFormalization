import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualMeridianChart
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiRadialCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedPlanarReturn
import Mathlib.Analysis.Normed.Operator.Banach

/-! Recover the actual lifted short-arc disk and its protected slit sheet
from the flattened original contour and its exact round-reference shell. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Function Metric Set Topology Schoenflies
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem compact_subset_closed_jordan_of_frontier_subset {J A : Set Plane}
    (hJ : IsJordanCurve J) (hA : IsCompact A) (hFront : frontier A ⊆ closedRegion J) :
    A ⊆ closedRegion J := by
  have hSep := jordan_curve_theorem hJ
  have hCover : outside J ⊆ interior A ∪ Aᶜ := by
    intro x hx
    by_cases h : x ∈ A
    · left
      by_contra hn
      have hj := hFront ⟨subset_closure h,hn⟩
      rcases hj with hj | hj
      · exact outside_subset_compl hx hj
      · exact disjoint_left.mp disjoint_inside_outside hj hx
    · exact Or.inr h
  have hOutside : outside J ⊆ Aᶜ := (hSep.isConnected_outside.isPreconnected.subset_or_subset
    isOpen_interior hA.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hCover).resolve_left
      (fun h => hSep.not_isBounded_outside (hA.isBounded.subset (h.trans interior_subset)))
  intro x hx
  by_contra h
  have hOffJ : x ∈ Jᶜ := fun hj => h (Or.inl hj)
  rw [← inside_union_outside] at hOffJ
  exact (hOutside (hOffJ.resolve_left fun hi => h (Or.inr hi))) hx

private theorem closed_reference_ball_subset_closed_jordan {J : Set Plane} (hJ : IsJordanCurve J)
    (hOrigin : (0 : Plane) ∈ inside J) {r : ℝ} (hr : 0 < r) (hOuter : ∀ x ∈ J, r ≤ ‖x‖) :
    closedBall (0 : Plane) r ⊆ closedRegion J := by
  have hSep := jordan_curve_theorem hJ
  have hCover : ball (0 : Plane) r ⊆ inside J ∪ outside J := by
    rw [inside_union_outside]
    intro x hx h
    exact (hOuter x h).not_gt (by simpa only [mem_ball,dist_zero_right] using hx)
  have hBall : ball (0 : Plane) r ⊆ inside J := ((convex_ball (0 : Plane) r).isPreconnected.subset_or_subset
    hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hCover).resolve_right
      (fun h => disjoint_left.mp disjoint_inside_outside hOrigin (h (mem_ball_self hr)))
  rw [←closure_ball (0 : Plane) hr.ne']
  exact closure_minimal (hBall.trans subset_union_right) (isClosed_union_inside hSep)

private theorem original_fermi_closed_meridian_radius_norm (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (x : ℍ) :
    let P := conjugator γ hγ
    let d := originalFermiSecantChart P
    let e := original_fermi_jordan_rendering γ hγ
    ‖(e (OrbitSurface.projection (Subgroup.zpowers γ) x)).val‖ = Real.exp (d x).im := by
  let P := conjugator γ hγ
  let d := originalFermiSecantChart P
  let e := original_fermi_jordan_rendering γ hγ
  have h : x = P • fermiPoint (d x).im (d x).re := by apply d.injective; rw [originalFermiSecantChart_point]
  change ‖(e (OrbitSurface.projection (Subgroup.zpowers γ) x)).val‖ = Real.exp (d x).im
  conv_lhs => rw [h]
  exact (original_fermi_rendered_meridian_segment γ hγ (d x).re).1 (d x).im

private theorem original_fermi_cyclic_angle_and_height_of_eq (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|)
    {x y : ℍ} (he : OrbitSurface.projection (Subgroup.zpowers γ) x = OrbitSurface.projection (Subgroup.zpowers γ) y) :
    let d := originalFermiSecantChart (conjugator γ hγ)
    (d x).im = (d y).im ∧ ∃ n : ℤ, (d y).re = (d x).re+(n : ℝ)*translationLength γ := by
  let K := Subgroup.zpowers γ
  let d := originalFermiSecantChart (conjugator γ hγ)
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff K x y).mp he
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp δ.property
  have hY : y = γ^n • x := hδ.symm.trans (congrArg (fun g : SL(2, ℝ) => g • x) hn.symm)
  have hc : d y = d x+(n : ℂ)*(translationLength γ : ℂ) :=
    (congrArg d hY).trans (original_fermi_secant_chart_deck_zpow γ hγ x n)
  refine ⟨?_,n,?_⟩
  · simpa only [Complex.add_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,add_zero] using (congrArg Complex.im hc).symm
  · simpa only [Complex.add_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re hc

/-- The original flat-margin arc and its literal target chord bound a
charted compact disk inside the same protected cut, in a slit avoiding
all nontrivial deck identifications. The disk misses every remote time
of the complementary flat original arc under the actual projection. -/
theorem exists_actual_fermi_terminal_cap_in_original_slit {ι : Type*} [Finite ι]
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (σ R : ℝ)
    (q : ℝ → ℍ) (hq : Continuous q) (fixed : ι → ClosedLoop (OrbitSurface Γ))
    {a b : ℝ} (hab : a < b) (hShort : b < a+1) (hqInj : InjOn q (Icc a b)) :
    let π := OrbitSurface.projection Γ
    let P := conjugator γ hγ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_fermi_jordan_rendering γ hγ
    let J := range (fun t : ℝ => (e (πK (q t))).val)
    let B := (fun x : OrbitSurface K => (e x).val) ⁻¹' (closedRegion J \ ball 0 (Real.exp R))
    let d := originalFermiSecantChart P
    let θ (t : ℝ) := (d (q t)).re
    let ρ (t : ℝ) := (d (q t)).im
    let L := translationLength (γ : SL(2, ℝ))
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      B ⊆ V → (∀ t, πK (q t) ∈ V) → (∀ i, Disjoint (fixed i).trace (p '' B)) →
      IsJordanCurve J → (0 : Plane) ∈ inside J → (∀ t, R ≤ ρ t) →
      (∀ t ∈ Icc a b, θ t ∈ Ioo σ (σ+L)) → θ a < θ b → ρ a = R → ρ b = R →
      (∀ t ∈ Ioo a b, R < ρ t) →
      (∀ t ∈ Ioo b (a+1), ρ t = R ∧ θ b < θ t ∧ θ t < θ a+L) →
      ∃ (k : ℂ ≃ₜ ℍ) (A U : Set ℍ), k '' closedBall 0 1 = A ∧ A ⊆ U ∧ IsOpen U ∧ InjOn π U ∧
        π '' U ⊆ interior (imageDomain Γ C) ∧ (∀ i, Disjoint (fixed i).trace (π '' U)) ∧
        q '' Icc a b ⊆ A ∧ segment ℝ (d (q b)) (d (q a)) ⊆ d '' A ∧
        ∀ l h : ℝ, l < a → b < h → h < l+1 → Disjoint (π '' A) ((π ∘ q) '' Icc h (l+1)) := by
  let π := OrbitSurface.projection Γ
  let P := conjugator γ hγ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  let e := original_fermi_jordan_rendering γ hγ
  let c (x : OrbitSurface K) := (e x).val
  let J := range (fun t : ℝ => c (πK (q t)))
  let B := c ⁻¹' (closedRegion J \ ball 0 (Real.exp R))
  let d := originalFermiSecantChart P
  let L := translationLength (γ : SL(2, ℝ))
  let θ (t : ℝ) := (d (q t)).re
  let ρ (t : ℝ) := (d (q t)).im
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hIV hVIn hBV hQOld hProtect hJ hOrigin hRad hSlit hθ hRadA hRadB hAbove hAway
  let E := complexToPolygonPlane
  let z := d.trans E.toHomeomorph
  let X : Plane →L[ℝ] ℝ := Complex.reCLM.comp E.symm.toContinuousLinearMap
  let Y : Plane →L[ℝ] ℝ := Complex.imCLM.comp E.symm.toContinuousLinearMap
  have hX (x : ℍ) : X (z x) = (d x).re := congrArg Complex.re (E.symm_apply_apply (d x))
  have hY (x : ℍ) : Y (z x) = (d x).im := congrArg Complex.im (E.symm_apply_apply (d x))
  let Ja := (z ∘ q) '' Icc a b
  let Jb := segment ℝ (z (q b)) (z (q a))
  let J₀ := Ja ∪ Jb
  let A := z.symm '' closedRegion J₀
  let q₀ (t : ℝ) := z (q (reparam a b t))
  have hArca : IsArcBetween Ja (z (q a)) (z (q b)) := by
    refine ⟨q₀,((z.continuous.comp hq).comp continuous_reparam).continuousOn,?_,?_,?_,?_⟩
    · intro t ht u hu he
      apply reparam_injective hab.ne
      apply hqInj ?_ ?_ (z.injective he)
      · exact (image_reparam_I.trans (uIcc_of_le hab.le)).subset (mem_image_of_mem (reparam a b) ht)
      · exact (image_reparam_I.trans (uIcc_of_le hab.le)).subset (mem_image_of_mem (reparam a b) hu)
    · calc
        q₀ '' unitInterval = (z ∘ q) '' (reparam a b '' unitInterval) := (image_image (z ∘ q) (reparam a b) unitInterval).symm
        _ = Ja := by rw [image_reparam_I,uIcc_of_le hab.le]
    · change z (q (reparam a b 0)) = _; rw [reparam_zero]
    · change z (q (reparam a b 1)) = _; rw [reparam_one]
  have heAB : z (q b) ≠ z (q a) := by
    intro he
    have hqEq := congrArg X he
    rw [hX,hX] at hqEq
    exact hθ.ne hqEq.symm
  have hArcb : IsArcBetween Jb (z (q b)) (z (q a)) := by
    refine ⟨AffineMap.lineMap (z (q b)) (z (q a)),?_,(AffineMap.lineMap_injective ℝ heAB).injOn,?_,?_,?_⟩
    · exact AffineMap.lineMap_continuous.continuousOn
    · exact (segment_eq_image_lineMap ℝ (z (q b)) (z (q a))).symm
    · exact AffineMap.lineMap_apply_zero _ _
    · exact AffineMap.lineMap_apply_one _ _
  have hLine (y : Plane) (hy : y ∈ Jb) : Y y = R := by
    change y ∈ segment ℝ (z (q b)) (z (q a)) at hy
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,hY,hY]
    change (1-t)*ρ b+t*ρ a = R
    have hA' : ρ a = R := hRadA
    have hB' : ρ b = R := hRadB
    rw [hA',hB']
    ring
  have hJ₀ : IsJordanCurve J₀ := IsJordanCurve.of_two_arcs hArca hArcb (by
    rintro _ ⟨t,ht,rfl⟩ hz
    have hρt : ρ t = R := (hY _).symm.trans (hLine _ hz)
    by_cases ha : t = a
    · exact Or.inl (congrArg (z ∘ q) ha)
    by_cases hb : t = b
    · exact Or.inr (congrArg (z ∘ q) hb)
    exact False.elim ((hAbove t ⟨lt_of_le_of_ne ht.1 (Ne.symm ha),lt_of_le_of_ne ht.2 hb⟩).ne hρt.symm))
  let H := {y : Plane | σ < X y} ∩ ({y : Plane | X y < σ+L} ∩ {y : Plane | R ≤ Y y})
  have hH : Convex ℝ H := (convex_halfSpace_gt X.toLinearMap.isLinear σ).inter
    ((convex_halfSpace_lt X.toLinearMap.isLinear (σ+L)).inter (convex_halfSpace_ge Y.toLinearMap.isLinear R))
  have hCar : J₀ ⊆ H := by
    have hA : Ja ⊆ H := by
      rintro _ ⟨t,ht,rfl⟩
      change σ < X (z (q t)) ∧ X (z (q t)) < σ+L ∧ R ≤ Y (z (q t))
      simp only [hX,hY]
      exact ⟨(hSlit t ht).1,(hSlit t ht).2,hRad t⟩
    exact union_subset hA (hH.segment_subset (hA ⟨b,⟨hab.le,le_rfl⟩,rfl⟩) (hA ⟨a,⟨le_rfl,hab.le⟩,rfl⟩))
  have hKSlit : closedRegion J₀ ⊆ H := union_subset hCar
    (inside_subset_of_convex_superset hH ⟨z (q a),hCar (Or.inl ⟨a,⟨le_rfl,hab.le⟩,rfl⟩)⟩ hCar)
  have hAwayLine (x : ℍ) (hx : x ∈ A) (hr : (d x).im = R) :
      (d x).re ∈ Icc (θ a) (θ b) := by
    have hx' : z x ∈ closedRegion J₀ := by
      obtain ⟨y,hy,he⟩ := hx
      exact ((congrArg z he).symm.trans (z.apply_symm_apply y)) ▸ hy
    have hInside : ∀ y ∈ inside J₀, R < Y y := by
      have hIm : Y '' inside J₀ ⊆ Ici R := by
        rintro _ ⟨x,hx,rfl⟩
        exact (hKSlit (Or.inr hx)).2.2
      have hYO : IsOpen (Y '' inside J₀) := Y.isOpenMap
        (fun t => ⟨E ⟨0,t⟩,congrArg Complex.im (E.symm_apply_apply ⟨0,t⟩)⟩) _ (jordan_curve_theorem hJ₀).isOpen_inside
      intro y hy
      simpa only [interior_Ici,mem_Ioi] using interior_maximal hIm hYO (mem_image_of_mem Y hy)
    have hHeight : Y (z x) = R := (hY x).trans hr
    have hCar' : z x ∈ J₀ := hx'.resolve_right fun hi => (hInside _ hi).ne hHeight.symm
    rcases hCar' with ⟨t,ht,he⟩ | hs
    · have he' : q t = x := z.injective he
      have hρt : ρ t = R := congrArg (fun x => (d x).im) he' |>.trans hr
      rcases eq_or_ne t a with rfl | hta
      · exact he' ▸ left_mem_Icc.mpr hθ.le
      rcases eq_or_ne t b with rfl | htb
      · exact he' ▸ right_mem_Icc.mpr hθ.le
      exact False.elim ((hAbove t ⟨lt_of_le_of_ne ht.1 hta.symm,lt_of_le_of_ne ht.2 htb⟩).ne hρt.symm)
    · have hS : Jb ⊆ X ⁻¹' Icc (θ a) (θ b) :=
        ((convex_Icc (θ a) (θ b)).linear_preimage X.toLinearMap).segment_subset
          (by change X (z (q b)) ∈ Icc (θ a) (θ b); rw [hX]; exact right_mem_Icc.mpr hθ.le)
          (by change X (z (q a)) ∈ Icc (θ a) (θ b); rw [hX]; exact left_mem_Icc.mpr hθ.le)
      have hXx : X (z x) ∈ Icc (θ a) (θ b) := hS hs
      rwa [hX] at hXx
  let G (y : Plane) := c (πK (z.symm y))
  have hGOpen : IsOpenMap G := ((isClosed_singleton.isOpen_compl : IsOpen ({(0 : Plane)} : Set Plane)ᶜ).isOpenMap_subtype_val.comp
    (e.isOpenMap.comp ((OrbitSurface.isOpenQuotientMap_projection K).isOpenMap.comp z.symm.isOpenMap)))
  have hGCont : Continuous G := continuous_subtype_val.comp (e.continuous.comp
    ((OrbitSurface.continuous_projection K).comp z.symm.continuous))
  have hG (x : ℍ) : G (z x) = c (πK x) := congrArg (c ∘ πK) (z.symm_apply_apply x)
  have hGN (y : Plane) : ‖G y‖ = Real.exp (Y y) := by
    change ‖c (πK (z.symm y))‖ = _
    rw [original_fermi_closed_meridian_radius_norm _ hγ (z.symm y)]
    exact congrArg Real.exp ((hY (z.symm y)).symm.trans (congrArg Y (z.apply_symm_apply y)))
  have hACompact : IsCompact (closedRegion J₀) := by
    have hS := jordan_curve_theorem hJ₀
    have hCl : closedRegion J₀ = closure (inside J₀) := by
      rw [(IsRegionOf.inside J₀).closure_eq hS]
      exact union_comm _ _
    rw [hCl]
    exact hS.isBounded_inside.isCompact_closure
  have hGJ : G '' J₀ ⊆ closedRegion J := by
    have hBall := closed_reference_ball_subset_closed_jordan hJ hOrigin (Real.exp_pos R) (by
      rintro _ ⟨t,rfl⟩
      rw [original_fermi_closed_meridian_radius_norm _ hγ]
      exact Real.exp_le_exp.mpr (hRad t))
    rintro _ ⟨y,(⟨t,ht,rfl⟩ | hy),rfl⟩
    · exact Or.inl ⟨t,(hG (q t)).symm⟩
    · exact hBall (by rw [mem_closedBall,dist_zero_right,hGN,hLine y hy])
  have hFront : frontier (G '' closedRegion J₀) ⊆ closedRegion J := by
    intro x hx
    have hx' := (hACompact.image hGCont).isClosed.frontier_subset hx
    obtain ⟨y,hy,rfl⟩ := hx'
    have hy' : y ∉ interior (closedRegion J₀) := fun h => hx.2
      (interior_maximal (image_mono interior_subset) (hGOpen _ isOpen_interior) (mem_image_of_mem G h))
    have hyJ : y ∈ J₀ := by
      rcases hy with hj | hin
      · exact hj
      exact False.elim (hy' (interior_maximal subset_union_right (jordan_curve_theorem hJ₀).isOpen_inside hin))
    exact hGJ ⟨y,hyJ,rfl⟩
  have hGI : G '' closedRegion J₀ ⊆ closedRegion J := compact_subset_closed_jordan_of_frontier_subset
    hJ (hACompact.image hGCont) hFront
  have hAB : MapsTo πK A B := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨hGI ⟨y,hy,rfl⟩,?_⟩
    change G y ∉ ball (0 : Plane) (Real.exp R)
    rw [mem_ball,dist_zero_right,hGN]
    exact (Real.exp_le_exp.mpr (hKSlit hy).2.2).not_gt
  let T := ⋃ i, (fixed i).trace
  let U := πK ⁻¹' V ∩ ((fun x : ℍ => (d x).re) ⁻¹' Ioo σ (σ+L) ∩ π ⁻¹' Tᶜ)
  have hT : IsClosed T := isClosed_iUnion_of_finite (fun i => (isCompact_range (fixed i).map.continuous).isClosed)
  have hU : IsOpen U := (hV.preimage (OrbitSurface.continuous_projection K)).inter
    ((isOpen_Ioo.preimage (Complex.continuous_re.comp d.continuous)).inter
      (hT.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ)))
  have hP (x : ℍ) : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ hK x
  have hAU : A ⊆ U := by
    rintro _ ⟨y,hy,rfl⟩
    have hAy := hAB (show z.symm y ∈ A from ⟨y,hy,rfl⟩)
    have hXy : (d (z.symm y)).re = X y := (hX _).symm.trans (congrArg X (z.apply_symm_apply y))
    refine ⟨hBV hAy,?_,?_⟩
    · change (d (z.symm y)).re ∈ Ioo σ (σ+L)
      rw [hXy]
      exact ⟨(hKSlit hy).1,(hKSlit hy).2.1⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hProtect i) hi ⟨πK (z.symm y),hAy,hP _⟩
  have hL : 0 < L := translationLength_pos _ hγ
  have hInjU : InjOn π U := by
    intro x hx y hy he
    have hk : πK x = πK y := hIV hx.1 hy.1 ((hP _).trans (he.trans (hP _).symm))
    obtain ⟨hHeight,m,hm⟩ := original_fermi_cyclic_angle_and_height_of_eq (γ : SL(2, ℝ)) hγ hk
    have hMl : (-1 : ℝ) < (m : ℝ) := by
      by_contra! H
      have hMul := mul_le_mul_of_nonneg_right H hL.le
      linarith [hm,hx.2.1.2,hy.2.1.1]
    have hMh : (m : ℝ) < 1 := by
      by_contra! H
      have hMul := mul_le_mul_of_nonneg_right H hL.le
      linarith [hm,hx.2.1.1,hy.2.1.2]
    have hl : (-1 : ℤ) < m := by exact_mod_cast hMl
    have hh : m < (1 : ℤ) := by exact_mod_cast hMh
    have hZero : m = 0 := by omega
    apply d.injective
    exact Complex.ext (by simpa only [hZero,Int.cast_zero,zero_mul,add_zero] using hm.symm) hHeight
  obtain ⟨k,hK⟩ := exists_chart_of_rendered_jordan_disk hJ₀
  let E₀ := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  let k' : ℂ ≃ₜ ℍ := E₀.trans (k.trans z.symm)
  have hAchart : k' '' closedBall (0 : ℂ) 1 = A := by
    have hE : E₀ '' closedBall (0 : ℂ) 1 = closedBall (0 : Plane) 1 := by
      ext x
      obtain ⟨y,rfl⟩ := E₀.surjective x
      rw [E₀.injective.mem_set_image,mem_closedBall,mem_closedBall,dist_zero_right,dist_zero_right]
      rw [show ‖E₀ y‖ = ‖y‖ from WP.Topology.DiskCrosscut.complexPlane_norm y]
    change ((z.symm ∘ k) ∘ E₀) '' closedBall (0 : ℂ) 1 = _
    calc
      _ = (z.symm ∘ k) '' (E₀ '' closedBall (0 : ℂ) 1) := (image_image _ _ _).symm
      _ = (z.symm ∘ k) '' closedBall (0 : Plane) 1 := congrArg ((z.symm ∘ k) '' ·) hE
      _ = z.symm '' (k '' closedBall (0 : Plane) 1) := (image_image z.symm k _).symm
      _ = A := congrArg (z.symm '' ·) hK
  have hChord : segment ℝ (d (q b)) (d (q a)) ⊆ d '' A := by
    intro x hx
    have hxE : E x ∈ Jb := by
      have he : E '' segment ℝ (d (q b)) (d (q a)) = Jb :=
        image_segment ℝ E.toLinearEquiv.toLinearMap.toAffineMap (d (q b)) (d (q a))
      exact he ▸ mem_image_of_mem E hx
    refine ⟨z.symm (E x),⟨E x,Or.inl (Or.inr hxE),rfl⟩,?_⟩
    change d (d.symm (E.symm (E x))) = x
    rw [d.apply_symm_apply,E.symm_apply_apply]
  refine ⟨k',A,U,hAchart,hAU,hU,hInjU,?_,?_,?_,hChord,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hVIn ⟨πK x,hx.1,hP x⟩
  · intro i
    apply disjoint_left.mpr
    rintro _ hi ⟨x,hx,rfl⟩
    exact hx.2.2 (mem_iUnion.mpr ⟨i,hi⟩)
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨z (q t),Or.inl (Or.inl ⟨t,ht,rfl⟩),z.symm_apply_apply _⟩
  · intro l h hl hh hShort'
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨t,ht,he⟩
    have ht' : t ∈ Ioo b (a+1) := ⟨hh.trans_le ht.1,by linarith [ht.2]⟩
    have hk : πK x = πK (q t) := hIV (hBV (hAB hx)) (hQOld t) ((hP _).trans (he.symm.trans (hP _).symm))
    obtain ⟨hEq,m,hm⟩ := original_fermi_cyclic_angle_and_height_of_eq (γ : SL(2, ℝ)) hγ hk
    obtain ⟨hRadius,hLθ,hRθ⟩ := hAway t ht'
    have hr' : (d x).im = R := hEq.trans hRadius
    have hAx := hAwayLine x hx hr'
    have hm₀ : 0 < (m : ℝ) := by
      by_contra! H
      have hMul := mul_nonpos_of_nonpos_of_nonneg H hL.le
      linarith [hm,hLθ,hAx.2]
    have hm₁ : (m : ℝ) < 1 := by
      by_contra! H
      have hMul := mul_le_mul_of_nonneg_right H hL.le
      linarith [hm,hRθ,hAx.1]
    have h₀ : 0 < m := by exact_mod_cast hm₀
    have h₁ : m < (1 : ℤ) := by exact_mod_cast hm₁
    omega

end WP.Spectral.RelativeGeodesic
