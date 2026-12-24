import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRenderedAnnularShell
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualInnerFermiParallelPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicInteriorReferenceAnnulus

/-! The exact Fermi annular placement uses the protected cyclic shell
deduced from the original disjoint contour, rail and companion decks. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar
open WP.External.ShortComplementaryRegionGeometry WP.Topology.ActualEssentialAnnulus
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem actual_compact_jordan_region (A J : Set Plane) (hA : IsCompact A)
    (hFront : frontier A = J) (hJ : IsJordanCurve J) (hI : (0 : Plane) ∈ interior A) :
    A = closedRegion J ∧ (0 : Plane) ∈ inside J := by
  have hCover : Jᶜ ⊆ interior A ∪ Aᶜ := by
    intro x hx
    by_cases ha : x ∈ A
    · left
      by_contra hi
      apply hx
      rw [← hFront]
      exact ⟨subset_closure ha,hi⟩
    · exact Or.inr ha
  have hDis : Disjoint (interior A) Aᶜ := disjoint_compl_right.mono_left interior_subset
  have hSep := jordan_curve_theorem hJ
  have hOut : outside J ⊆ Aᶜ := (hSep.isConnected_outside.isPreconnected.subset_or_subset
    isOpen_interior hA.isClosed.isOpen_compl hDis (outside_subset_compl.trans hCover)).resolve_left
      (fun hn => hSep.not_isBounded_outside (hA.isBounded.subset (hn.trans interior_subset)))
  have hO : (0 : Plane) ∈ inside J := by
    have hOff : (0 : Plane) ∈ Jᶜ := by
      rw [← hFront]
      exact fun h => h.2 hI
    rw [← inside_union_outside] at hOff
    exact hOff.resolve_right (fun ho => hOut ho (interior_subset hI))
  have hIn : inside J ⊆ interior A := (hSep.isConnected_inside.isPreconnected.subset_or_subset
    isOpen_interior hA.isClosed.isOpen_compl hDis (inside_subset_compl.trans hCover)).resolve_right
      (fun hn => hn hO (interior_subset hI))
  refine ⟨Subset.antisymm ?_ (union_subset ?_ (hIn.trans interior_subset)),hO⟩
  · intro x hx
    by_contra hn
    have hxJ : x ∈ Jᶜ := fun h => hn (Or.inl h)
    rw [← inside_union_outside] at hxJ
    exact hOut (hxJ.resolve_left fun hi => hn (Or.inr hi)) hx
  · rw [← hFront]
    exact hA.isClosed.frontier_subset

/-- The real polar norm reads the original signed Fermi radius everywhere
on the original upper-half-plane lift. -/
theorem original_fermi_jordan_rendering_norm (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (x : ℍ) :
    ‖(original_fermi_jordan_rendering γ hγ (OrbitSurface.projection (Subgroup.zpowers γ) x)).val‖ =
      Real.exp (originalFermiSecantChart (conjugator γ hγ) x).im := by
  let P := conjugator γ hγ
  let d := originalFermiSecantChart P
  have hx : P • fermiPoint (d x).im (d x).re = x := by
    apply d.injective
    rw [originalFermiSecantChart_point]
  conv_lhs => rw [← hx]
  exact (original_fermi_rendered_meridian_segment γ hγ (d x).re).1 (d x).im

private theorem closed_original_jordan_region_subset_ball {J : Set Plane} (hJ : IsJordanCurve J)
    {R : ℝ} (hR : 0 < R) (hSmall : J ⊆ ball 0 R) : closedRegion J ⊆ ball 0 R := by
  have hSep := jordan_curve_theorem hJ
  intro x hx
  by_contra hFar
  have hxIn : x ∈ inside J := hx.resolve_left fun hj => hFar (hSmall hj)
  have hRadius : R ≤ ‖x‖ := le_of_not_gt (by simpa only [mem_ball,dist_zero_right] using hFar)
  have hxPos : 0 < ‖x‖ := hR.trans_le hRadius
  let ray := (fun r : ℝ => r • x) '' Ici 1
  have hRayConn : IsPreconnected ray := (convex_Ici (1 : ℝ)).isPreconnected.image _
    (continuous_id.smul continuous_const).continuousOn
  have hRay : ray ⊆ inside J ∪ outside J := by
    rw [inside_union_outside]
    rintro _ ⟨t,ht,rfl⟩ hj
    have hNorm : R ≤ ‖t • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ht)]
      exact hRadius.trans (le_mul_of_one_le_left (norm_nonneg x) ht)
    exact hNorm.not_gt (by simpa only [mem_ball,dist_zero_right] using hSmall hj)
  have hxRay : x ∈ ray := ⟨1,mem_Ici.mpr le_rfl,one_smul ℝ x⟩
  have hRayIn : ray ⊆ inside J := (hRayConn.subset_or_subset hSep.isOpen_inside hSep.isOpen_outside
    disjoint_inside_outside hRay).resolve_right
      (fun h => disjoint_left.mp disjoint_inside_outside hxIn (h hxRay))
  obtain ⟨B,hB⟩ := hSep.isBounded_inside.subset_closedBall (0 : Plane)
  let a := (|B|+1)/‖x‖ + 1
  have ha : 1 ≤ a := le_add_of_nonneg_left (div_nonneg (by positivity) hxPos.le)
  have hOutside : ‖a • x‖ ≤ B := by
    have he := hB (hRayIn (show a • x ∈ ray from ⟨a,ha,rfl⟩))
    simpa only [mem_closedBall,dist_zero_right] using he
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ha)] at hOutside
  have hEq : a * ‖x‖ = |B| + 1 + ‖x‖ := by
    rw [show a = (|B|+1)/‖x‖ + 1 from rfl,add_mul,div_mul_cancel₀ _ hxPos.ne',one_mul]
  linarith only [hOutside,hEq,le_abs_self B,hxPos]

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- A disjoint original contour on the outer side of an interior Fermi
parallel can be moved exactly onto it. A protected companion can have a different original deck class or
be a literal same-class parallel outside the active radial shell. -/
theorem exists_actual_original_outer_fermi_parallel_placement_with_separated_companions {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R : ℝ)
    (hTube : |R| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0) :
    let P := conjugator γ hγ
    let Rail := range (fun s : ℝ => π (P • fermiPoint R s))
    Rail ⊆ interior (imageDomain Γ C) →
    Disjoint (range (π ∘ q)) Rail →
    (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) →
    (∀ i, Disjoint (fixed i).trace Rail) →
    (∀ t, R < (originalFermiSecantChart P (q t)).im) →
    (∀ i, (∀ c : Γ, ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ))) ∨
      ∃ r : ℝ, (δ i = γ ∨ δ i = γ⁻¹) ∧
        (∀ t : unitInterval, (originalFermiSecantChart P (Lδ i t)).im = r) ∧
        (r < R ∨ ∀ t, (originalFermiSecantChart P (q t)).im < r)) →
    ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t + 1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  let P := conjugator γ hγ
  let ell := translationLength (γ : SL(2, ℝ))
  let width := Real.arsinh (1 / Real.sinh (ell / 2))
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  let e := original_fermi_jordan_rendering γ hγ
  let c (x : OrbitSurface K) := (e x).val
  let render (w : ℝ → ℍ) (t : ℝ) := c (πK (w t))
  dsimp only
  intro hRail hDis hFixedq hFixedRail hOuter hSeparated
  have hCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  let f := closedLoop_of_periodic_lift q hCont γ hDeck
  let L : C(unitInterval, ℍ) := ⟨fun t => q t.val,hCont.comp continuous_subtype_val⟩
  have hf : f.Simple := closedLoop_of_periodic_lift_simple q hCont γ hDeck hSimple
  have hLEnd : L 1 = (γ : SL(2, ℝ)) • L 0 := by
    change q 1 = γ • q 0
    simpa only [zero_add] using hDeck 0
  have hPrimitive := FreeLoops.primitive_of_simple_hyperbolic_lift Γ f hf L (fun _ => rfl) γ hLEnd hγ
  have hγNe : γ ≠ 1 := by
    intro he
    rw [he] at hγ
    norm_num [Matrix.trace_fin_two] at hγ
  have hEll : 0 < ell := translationLength_pos γ hγ
  let rail (t : ℝ) := P • fermiPoint R (ell * t)
  have hRailCont : Continuous rail := (continuous_const_smul P).comp
    (fermiChart.symm.continuous.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
  have hRailDeck (t : ℝ) : rail (t + 1) = γ • rail t := by
    change P • fermiPoint R (ell * (t + 1)) = (γ : SL(2, ℝ)) • (P • fermiPoint R (ell * t))
    rw [mul_add,mul_one,← fermiPoint_deck_angular_step (γ : SL(2, ℝ)) hγ R (ell * t)]
  let g := closedLoop_of_periodic_lift rail hRailCont γ hRailDeck
  let Lg : C(unitInterval, ℍ) := ⟨fun t => rail t.val,hRailCont.comp continuous_subtype_val⟩
  have hLgEnd : Lg 1 = (γ : SL(2, ℝ)) • Lg 0 := by
    change rail 1 = γ • rail 0
    simpa only [zero_add] using hRailDeck 0
  obtain ⟨paths,hParam,_,_,_,hInj,_,_⟩ := exists_parallel_family_in_fermi_tube Γ f hf L
    (fun _ => rfl) γ hLEnd hγ width 1 zero_lt_one le_rfl le_rfl (fun _ : Unit => R)
    (fun _ => 0) (fun _ => 1) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hTube) (fun _ => Or.inl rfl)
  have hRailSimple : InjOn (π ∘ rail) (Ico (0 : ℝ) 1) := by
    have he : (fun s => π (paths () (0,s))) = π ∘ rail := by
      funext s
      rw [hParam]
      simp only [sub_self,zero_mul,sub_zero,one_mul,zero_add,Function.comp_apply,rail,P,ell]
    exact he ▸ hInj () 0
  have hg : g.Simple := closedLoop_of_periodic_lift_simple rail hRailCont γ hRailDeck hRailSimple
  have hfTrace : f.trace ⊆ range (π ∘ q) := by rintro _ ⟨t,rfl⟩; exact mem_range_self t.val
  have hgTrace : g.trace ⊆ range (fun s : ℝ => π (P • fermiPoint R s)) := by
    rintro _ ⟨t,rfl⟩
    exact mem_range_self (ell * t.val)
  let fK := cyclicLoop Γ γ L hLEnd
  let gK := cyclicLoop Γ γ Lg hLgEnd
  let eZ := original_fermi_polar_chart γ hγ false
  let W := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  have hNormW (x : ℂ) : ‖W x‖ = ‖x‖ := WP.Topology.DiskCrosscut.complexPlane_norm x
  let cZ (x : OrbitSurface K) := (eZ x).val
  let renderZ (w : ℝ → ℍ) (t : ℝ) := cZ (πK (w t))
  have hC (x : OrbitSurface K) : c x = W (cZ x) := rfl
  let toComplex : C(PuncturedPlane,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
  let renderLoop (v : ClosedLoop (OrbitSurface K)) := mapLoop toComplex (mapLoop (homeomorphMap eZ) v)
  have hPerZ (w : ℝ → ℍ) (hw : ∀ t, w (t+1) = γ • w t) : Periodic (renderZ w) 1 := by
    intro t
    change cZ (πK (w (t+1))) = cZ (πK (w t))
    rw [hw]
    exact congrArg cZ (OrbitSurface.projection_smul K (cyclicGenerator Γ γ) (w t))
  have hRenderTrace (w : ℝ → ℍ) (hw : ∀ t, w (t+1) = γ • w t)
      (v : ClosedLoop (OrbitSurface K)) (hv : ∀ t : unitInterval, v.map t = πK (w t.val)) :
      (renderLoop v).trace = range (renderZ w) := by
    rw [← (hPerZ w hw).image_Icc zero_lt_one 0,zero_add]
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨t.val,t.property,congrArg cZ (hv t).symm⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,congrArg cZ (hv ⟨t,ht⟩)⟩
  have hfRender : (renderLoop fK).trace = range (renderZ q) := hRenderTrace q hDeck fK (fun _ => rfl)
  have hgRender : (renderLoop gK).trace = range (renderZ rail) := hRenderTrace rail hRailDeck gK (fun _ => rfl)
  have hSphere : (renderLoop gK).trace = sphere (0 : ℂ) (Real.exp R) := by
    rw [hgRender]
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      rw [mem_sphere,dist_zero_right]
      exact original_fermi_polar_chart_norm γ hγ false R (ell*t)
    · intro y hy
      have hNorm : ‖y‖ = Real.exp R := by simpa only [mem_sphere,dist_zero_right] using hy
      have hy₀ : y ≠ 0 := fun he => (Real.exp_pos R).ne' (by simpa only [he,norm_zero] using hNorm.symm)
      obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective K (eZ.symm ⟨y,hy₀⟩)
      have hxY : cZ (πK x) = y := by
        change (eZ (πK x)).val = y
        change (eZ (OrbitSurface.projection K x)).val = y
        rw [hx]
        exact congrArg Subtype.val (eZ.apply_symm_apply _)
      let d := originalFermiSecantChart P
      have hRadius : (d x).im = R := by
        apply Real.exp_injective
        rw [← original_fermi_jordan_rendering_norm γ hγ x]
        change ‖c (πK x)‖ = Real.exp R
        rw [hC,hxY,WP.Topology.DiskCrosscut.complexPlane_norm]
        exact hNorm
      have hFermi : P • fermiPoint R (d x).re = x := by
        apply d.injective
        rw [originalFermiSecantChart_point]
        exact Complex.ext rfl hRadius.symm
      refine ⟨(d x).re / ell,?_⟩
      change cZ (πK (P • fermiPoint R (ell * ((d x).re / ell)))) = y
      rw [mul_div_cancel₀ _ hEll.ne',hFermi,hxY]
  have hRNorm : ∀ t, Real.exp R < ‖render q t‖ := by
    intro t
    change Real.exp R < ‖c (πK (q t))‖
    rw [show ‖c (πK (q t))‖ = _ from original_fermi_jordan_rendering_norm γ hγ (q t)]
    exact Real.exp_lt_exp.mpr (hOuter t)
  have hRenderInj : InjOn (render q) (Ico (0 : ℝ) 1) := by
    intro a ha b hb he
    have hh : πK (q a) = πK (q b) := e.injective (Subtype.ext he)
    exact hSimple ha hb (congrArg p hh)
  have hJ : IsJordanCurve (range (render q)) := by
    refine ⟨render q,⟨(continuous_subtype_val.comp (e.continuous.comp
      ((OrbitSurface.continuous_projection K).comp hCont))).continuousOn,
      ?_,hRenderInj⟩,?_⟩
    · have he := hPerZ q hDeck 0
      have he' := congrArg W he
      change W (renderZ q 0) = W (renderZ q 1)
      simpa only [zero_add] using he'.symm
    · have hP : Periodic (render q) 1 := fun t => congrArg W (hPerZ q hDeck t)
      simpa only [zero_add] using hP.image_Icc zero_lt_one 0
  have hfInside : f.trace ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨t,rfl⟩
    exact hInterior t.val
  obtain ⟨E,V,hE0,hV,hIV,hVin,hShell,hCompact,hFront⟩ :=
    exists_actual_round_rendered_cyclic_carrier Δ F z hz g f hg hf (hDis.mono hfTrace hgTrace).symm
      (hgTrace.trans hRail) hfInside Lg L γ hγNe hPrimitive rfl rfl
      hLgEnd hLEnd (Real.exp R) (Real.exp_pos R) eZ hSphere (by
        change ∀ x ∈ (renderLoop fK).trace, Real.exp R < ‖x‖
        rw [hfRender]
        rintro _ ⟨t,rfl⟩
        simpa only [render,renderZ,hC,hNormW] using hRNorm t)
  let A := cZ ⁻¹' (range E.map \ ball 0 (Real.exp R))
  let B := W '' range E.map
  have hRenderEq : W '' range (renderZ q) = range (render q) := by
    rw [← range_comp]
    rfl
  have hBFront : frontier B = range (render q) := by
    change frontier (W '' range E.map) = _
    rw [← W.image_frontier,E.frontier_eq]
    change W '' (renderLoop fK).trace = _
    rw [hfRender,hRenderEq]
  have hBCompact : IsCompact B := by
    let : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    exact (isCompact_range E.map.continuous).image W.continuous
  have hB0 : (0 : Plane) ∈ interior B := by
    change (0 : Plane) ∈ interior (W '' range E.map)
    rw [← W.image_interior]
    exact ⟨0,hE0,WP.Topology.DiskCrosscut.complexPlane_zero⟩
  obtain ⟨hBRegion,hOrigin⟩ := actual_compact_jordan_region B (range (render q)) hBCompact hBFront hJ hB0
  have hEq : A = c ⁻¹' (closedRegion (range (render q)) \ ball 0 (Real.exp R)) := by
    rw [← hBRegion]
    ext x
    change (cZ x ∈ range E.map ∧ cZ x ∉ ball 0 (Real.exp R)) ↔
      (c x ∈ W '' range E.map ∧ c x ∉ ball 0 (Real.exp R))
    rw [hC]
    have hRange : W (cZ x) ∈ W '' range E.map ↔ cZ x ∈ range E.map :=
      ⟨fun ⟨y,hy,he⟩ => (W.injective he) ▸ hy,mem_image_of_mem W⟩
    rw [hRange]
    simp only [mem_ball,dist_zero_right,hNormW]
  have hProtect (i : ι) : Disjoint (fixed i).trace (p '' A) := by
    have hFront' : Disjoint (fixed i).trace (p '' frontier A) := by
      rw [hFront,image_union,cyclicLoop_trace_project Γ γ g Lg rfl hLgEnd,
        cyclicLoop_trace_project Γ γ f L rfl hLEnd]
      exact disjoint_union_right.mpr ⟨(hFixedRail i).mono_right hgTrace,(hFixedq i).mono_right hfTrace⟩
    rcases hSeparated i with hExclude | ⟨r,hSame,hRadius,hOutside⟩
    · exact protected_trace_avoids_actual_cyclic_carrier Γ γ (δ i) A hCompact
        (fixed i) (Lδ i) (hLiftδ i) (hEndδ i) hExclude (hIV.mono hShell) hFront'
    · apply protected_same_primitive_lift_avoids_actual_cyclic_carrier Γ γ (δ i) hSame
        hγNe hPrimitive A hCompact (fixed i) (Lδ i) (hLiftδ i) (hEndδ i) (hIV.mono hShell) hFront'
      apply disjoint_left.mpr
      rintro _ ⟨t,rfl⟩ hm
      rw [hEq] at hm
      change c (πK (Lδ i t)) ∈ closedRegion (range (render q)) \ ball 0 (Real.exp R) at hm
      have hNorm : ‖c (πK (Lδ i t))‖ = Real.exp r := by
        rw [show ‖c (πK (Lδ i t))‖ = _ from original_fermi_jordan_rendering_norm γ hγ (Lδ i t),hRadius t]
      rcases hOutside with hLower | hUpper
      · apply hm.2
        rw [mem_ball,dist_zero_right,hNorm]
        exact Real.exp_lt_exp.mpr hLower
      · have hSmall : range (render q) ⊆ ball (0 : Plane) (Real.exp r) := by
          rintro _ ⟨s,rfl⟩
          rw [mem_ball,dist_zero_right]
          change ‖c (πK (q s))‖ < _
          rw [show ‖c (πK (q s))‖ = _ from original_fermi_jordan_rendering_norm γ hγ (q s)]
          exact Real.exp_lt_exp.mpr (hUpper s)
        have hContr := closed_original_jordan_region_subset_ball hJ (Real.exp_pos r) hSmall hm.1
        rw [mem_ball,dist_zero_right,hNorm] at hContr
        exact (lt_irrefl _ hContr).elim
  exact exists_actual_original_outer_fermi_parallel_placement Δ F z hz γ hγ R f hf q hq hReg
    (fun _ => rfl) hSimple hDeck fixed hNonNull V hV hIV hVin (by
      change c ⁻¹' (closedRegion (range (render q)) \ ball 0 (Real.exp R)) ⊆ V
      rw [← hEq]
      exact hShell)
    (fun i => by
      change Disjoint (fixed i).trace (p '' (c ⁻¹' (closedRegion (range (render q)) \ ball 0 (Real.exp R))))
      rw [← hEq]
      exact hProtect i) hJ hOrigin hRNorm

include hz in
/-- A disjoint original contour on the outer side of an interior Fermi
parallel can be moved exactly onto it. Every disjoint companion whose
original deck is excluded from this cyclic subgroup is fixed pointwise. -/
theorem exists_actual_original_outer_fermi_parallel_placement_of_disjoint {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R : ℝ)
    (hTube : |R| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0)
    (hExclude : ∀ i (c : Γ), ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ))) :
    let P := conjugator γ hγ
    let Rail := range (fun s : ℝ => π (P • fermiPoint R s))
    Rail ⊆ interior (imageDomain Γ C) →
    Disjoint (range (π ∘ q)) Rail →
    (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) →
    (∀ i, Disjoint (fixed i).trace Rail) →
    (∀ t, R < (originalFermiSecantChart P (q t)).im) →
    ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t + 1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  dsimp only
  intro hRail hDis hFixedq hFixedRail hOuter
  exact exists_actual_original_outer_fermi_parallel_placement_with_separated_companions Δ F z hz γ hγ R hTube
    q hq hReg hSimple hDeck hInterior fixed hNonNull δ Lδ hLiftδ hEndδ
    hRail hDis hFixedq hFixedRail hOuter (fun i => Or.inl (hExclude i))

end WP.Spectral.RelativeGeodesic
