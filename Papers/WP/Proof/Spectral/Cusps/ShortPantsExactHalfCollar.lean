import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.DisjointSimpleNecks
import Papers.WP.Proof.Geometry.SimpleCollarInvariance
import Papers.WP.Proof.Geometry.QuotientTubeDistance
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualCallerCellInjectivity
import Papers.WP.Proof.Spectral.Cheeger.DenseSignedCutDistance
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialExterior
import Papers.WP.Proof.Geometry.ActualCallerCutHalf.ActualCallerInwardHalf
import Papers.WP.Proof.Geometry.ActualCutNegativeHalf.ActualClosedFermiBandArea
import Papers.WP.Proof.Spectral.Supercritical.PrimitiveFermiPeriodic.Angle

/-! The distance used by the original short-pants linear cutoff is exactly
the radial distance on the embedded simple collar. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Geometry.HyperbolicCollar
open WP.External.ShortLoopStraighteningGeometry

/-- The quotient metric agrees with distance to the lifted axis throughout
the standard embedded collar of a simple original waist. -/
theorem simple_waist_distance_eq_in_collar (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (z : ℍ)
    (hz : infDist z (range (hyperbolicAxis γ hγ)) <
      Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) :
    infDist (OrbitSurface.projection Γ z)
      (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) =
      infDist z (range (hyperbolicAxis γ hγ)) := by
  let axis := range (hyperbolicAxis γ hγ)
  have hAxis : axis.Nonempty := range_nonempty _
  refine le_antisymm (WP.V5.Stage1.FermiCollar.infDist_projection_image_le Γ z axis hAxis) ?_
  apply (Metric.le_infDist (hAxis.image (OrbitSurface.projection Γ))).mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨b,hb⟩ := OrbitSurface.exists_dist_projection_eq Γ z y
  rw [hb]
  by_contra! hNear
  have hDist : dist (((b⁻¹ : Γ) : SL(2, ℝ)) • z) y = dist z ((b : SL(2, ℝ)) • y) := by
    have hIso := (isometry_smul ℍ (b : SL(2, ℝ))).dist_eq (((b⁻¹ : Γ) : SL(2, ℝ)) • z) y
    simpa only [Subgroup.coe_inv,smul_inv_smul] using hIso.symm
  have hInv : infDist (((b⁻¹ : Γ) : SL(2, ℝ)) • z) axis <
      Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) := by
    apply (Metric.infDist_le_dist_of_mem hy).trans_lt
    rw [hDist]
    exact hNear.trans hz
  obtain ⟨k,hk⟩ := simple_lift_collar_identification_is_power Γ f hf F hF γ hend hγ b⁻¹ z hz hInv
  have hpow : b = γ ^ (-k) := by
    rw [zpow_neg, ←hk, inv_inv]
  have hbCyc : (b : SL(2, ℝ)) ∈ Subgroup.zpowers (γ : SL(2, ℝ)) := by
    rw [hpow, Subgroup.coe_zpow]
    exact Subgroup.zpow_mem_zpowers _ _
  have hmem : (b : SL(2, ℝ)) • y ∈ axis :=
    hyperbolicAxis_range_invariant γ hγ ⟨b,hbCyc⟩ y hy
  exact (not_lt_of_ge (Metric.infDist_le_dist_of_mem hmem)) hNear

open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.DenseCheeger

/-- In the original period-one Fermi chart of a simple waist, the physical
distance to its trace is precisely the absolute radial coordinate. -/
theorem actual_short_waist_radial_distance (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (p : Plane)
    (hp : |p.1| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2))) :
    infDist (OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c).symm p))
      (Classes.trace Γ c) = |p.1| := by
  let u := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck = deckEquiv Γ γ :=
    ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic Γ u γ hdeck
  have hlen : Classes.length Γ c = translationLength γ :=
    representedAxis_period_eq Γ u γ hdeck
  let z := (actualPrimitiveFermiChart Γ c).symm p
  have hz : infDist z (range (hyperbolicAxis γ hγ)) = |p.1| := by
    rw [actual_upstairs_distance_Fermi]
    change |((actualPrimitiveFermiChart Γ c) z).1| = |p.1|
    rw [Homeomorph.apply_symm_apply]
  have htrace := representedAxis_projected_trace_eq Γ u γ hγ hdeck
  change infDist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ '' range u.axis) = _
  rw [htrace, simple_waist_distance_eq_in_collar Γ (primitiveLoop Γ u)
    (primitiveLoop_simple_of_period_inj Γ u hs) (primitiveLift Γ u) (fun _ => rfl)
    γ (primitiveLift_endpoints Γ u) hγ z (by rwa [hz, ← hlen])]
  exact hz

private theorem cutoff_inward_frontier_distance (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {U : Set (OrbitSurface Γ)}
    (hU : IsOpen U) (hUn : U.Nonempty) (hFrontN : (frontier U).Nonempty)
    {x : OrbitSurface Γ} (hx : x ∈ U) : infDist x Uᶜ = infDist x (frontier U) := by
  have hSub : frontier U ⊆ Uᶜ := by rw [hU.frontier_eq]; exact fun _ h => h.2
  apply le_antisymm (infDist_le_infDist_of_subset hSub hFrontN)
  have hl := infDist_frontier_le_abs_signedCutDistance (orbitSurface_ball_isPreconnected Γ)
    hU hUn (hFrontN.mono hSub) x
  rwa [signedCutDistance,infDist_zero_of_mem hx,sub_zero,abs_of_nonneg infDist_nonneg] at hl

/-- The actual ambient inward-distance cutoff takes its original radial
values on the standard collar, with zero on the other side of the cut. -/
theorem actual_pants_distance_cutoff_in_fermi_chart (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (c : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hFront : frontier (ambientComponentImage Γ F z) = Classes.trace Γ c)
    (p : Plane)
    (hp : |p.1| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2))) :
    let U := ambientComponentImage Γ F z
    let x := OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c).symm p)
    min 1 (infDist x Uᶜ) = if x ∈ U then min 1 |p.1| else 0 := by
  classical
  dsimp only
  let U := ambientComponentImage Γ F z
  let x := OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c).symm p)
  have hU : IsOpen U := ambientComponentImage_open Γ F z
  have hUn : U.Nonempty := ⟨_, z, mem_cutComponent Γ F z hz, rfl⟩
  have hFrontN : (frontier U).Nonempty := by
    rw [hFront]
    exact ⟨_, _, mem_range_self (0 : ℝ), rfl⟩
  by_cases hx : x ∈ U
  · rw [ite_eq_left hx, cutoff_inward_frontier_distance Γ hU hUn hFrontN hx,
      hFront, actual_short_waist_radial_distance Γ c hs p hp]
  · rw [ite_eq_right hx, infDist_zero_of_mem hx, min_eq_right zero_le_one]

open GlobalFactory WP.Geometry.HyperbolicModel.ConvexDomain

/-- For a genuine one-boundary cut component, exactly one signed physical
half of the full standard waist collar is inward. -/
theorem actual_one_boundary_pants_inward_half (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (v : Components Γ F) (c : F)
    (hOne : Nat.card (ConnectedComponents (boundary (groupAt Γ F v)
      (pieceDomain Γ F (GlobalFactory.lift Γ F v)))) = 1)
    (hFront : frontier (componentImage Γ F v) = Classes.trace Γ c.val) :
    ∃ b : Bool, ∀ p : Plane,
      |p.1| < Real.arsinh (1 / Real.sinh (Classes.length Γ c.val / 2)) →
      p.1 ≠ 0 →
      (OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c.val).symm p) ∈ componentImage Γ F v ↔
        decide (p.1 < 0) = b) := by
  classical
  let W := Real.arsinh (1 / Real.sinh (Classes.length Γ c.val / 2))
  let a : Components Γ F → ℂ := fun w => if w = v then 1 else 0
  let e := MarkedCut.globalSideEquiv Γ F hs hd
  let side (b : Bool) := (e.symm (c,b)).1
  have ha (w : Components Γ F) : a w = 1 ↔ w = v := by
    by_cases h : w = v <;> simp [a,h]
  have hSign (p : Plane) (hp : |p.1| < W) (hp₀ : p.1 ≠ 0) :
      OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c.val).symm p) ∈ componentImage Γ F v ↔
        side (decide (p.1 < 0)) = v := by
    let z := (actualPrimitiveFermiChart Γ c.val).symm p
    have hz : z ∈ cutOpen Γ F :=
      actual_class_collar_side_mem_cutOpen Γ F hs hd c.val c.property p hp hp₀
    have hVal := actualCoreBaseline_factory_point Γ F a z hz
    have hRadial : actualCoreBaseline Γ F a (OrbitSurface.projection Γ z) =
        a (side (decide (p.1 < 0))) := by
      have hW : 0 < W := (abs_nonneg _).trans_lt hp
      rcases lt_or_gt_of_ne hp₀ with hn | hp₁
      · have hp' : p.1 ∈ Ioo (-W) 0 := by
          rw [abs_of_neg hn] at hp
          exact ⟨by linarith, hn⟩
        simpa only [side,e,decide_eq_true hn] using
          actualCoreBaseline_Fermi_negative Γ F hs hd a c W hW le_rfl p hp'
      · have hp' : p.1 ∈ Ioo 0 W := ⟨hp₁, by simpa only [abs_of_pos hp₁] using hp⟩
        simpa only [side,e,decide_eq_false (not_lt_of_ge hp₁.le)] using
          actualCoreBaseline_Fermi_positive Γ F hs hd a c W hW le_rfl p hp'
    have hComp := componentImage_iff Γ F v ⟨OrbitSurface.projection Γ z,hz⟩
    change _ ↔ MarkedCut.factoryVertex Γ F z hz = v at hComp
    rw [hComp, ← ha, ← hVal, hRadial, ha]
  have hUnique (b d : Bool) (hb : side b = v) (hd' : side d = v) : b = d := by
    let : Subsingleton (ConnectedComponents (boundary (groupAt Γ F v)
      (pieceDomain Γ F (GlobalFactory.lift Γ F v)))) := (Nat.card_eq_one_iff_unique.mp hOne).1
    have hpair : ∀ x y : Σ w : Components Γ F, ConnectedComponents (boundary (groupAt Γ F w)
        (pieceDomain Γ F (GlobalFactory.lift Γ F w))), x.1 = v → y.1 = v → x = y := by
      rintro ⟨x,i⟩ ⟨y,j⟩ hx hy
      dsimp only at hx hy
      subst x y
      exact congrArg (Sigma.mk v) (Subsingleton.elim i j)
    exact congrArg Prod.snd (e.symm.injective (hpair _ _ hb hd'))
  let U := componentImage Γ F v
  obtain ⟨x₀,hx₀⟩ : (Classes.trace Γ c.val).Nonempty := ⟨_,_,mem_range_self (0 : ℝ),rfl⟩
  have hCl : x₀ ∈ closure U := by
    apply frontier_subset_closure
    exact hFront.symm ▸ hx₀
  have hW : 0 < W := Real.arsinh_pos_iff.mpr
    (div_pos zero_lt_one (Real.sinh_pos_iff.mpr (by linarith [Classes.length_pos Γ c.val])))
  have hxC : x₀ ∈ classCollar Γ c.val := by
    change infDist x₀ (Classes.trace Γ c.val) < W
    rw [infDist_zero_of_mem hx₀]
    exact hW
  have hOpen : IsOpen (classCollar Γ c.val) :=
    isOpen_lt (continuous_infDist_pt _) continuous_const
  obtain ⟨x,hx,hxU⟩ := mem_closure_iff.mp hCl _ hOpen hxC
  obtain ⟨p,hp,hpx⟩ := actual_class_collar_coordinates Γ c.val x hx
  have hp₀ : p.1 ≠ 0 := by
    intro hZero
    have hTrace : x ∈ Classes.trace Γ c.val := by
      have hrad := actual_short_waist_radial_distance Γ c.val (hs c.val c.property) p hp
      rw [hpx,hZero,abs_zero] at hrad
      have hClosed : IsClosed (Classes.trace Γ c.val) := hFront ▸ isClosed_frontier
      exact (hClosed.mem_iff_infDist_zero ⟨x₀,hx₀⟩).mpr hrad
    have hFrontX : x ∈ frontier U := hFront.symm ▸ hTrace
    rw [(componentImage_open Γ F v).frontier_eq] at hFrontX
    exact hFrontX.2 hxU
  let b := decide (p.1 < 0)
  have hb : side b = v := (hSign p hp hp₀).mp (hpx.symm ▸ hxU)
  refine ⟨b,fun q hq hq₀ => (hSign q hq hq₀).trans ?_⟩
  exact ⟨fun h => hUnique _ _ h hb, fun h => h.symm ▸ hb⟩

open MeasureTheory WP.V5.Stage1.PrimitiveFermiPeriodic
open scoped ENNReal

/-- The nonconstant part of the original distance cutoff is exactly the
inward open width-one physical band, quotiented by the original period. -/
theorem actual_short_pants_cutoff_active_band (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (v : Components Γ F) (c : F)
    (hOne : Nat.card (ConnectedComponents (boundary (groupAt Γ F v)
      (pieceDomain Γ F (GlobalFactory.lift Γ F v)))) = 1)
    (hFront : frontier (componentImage Γ F v) = Classes.trace Γ c.val)
    (hWidth : 1 < Real.arsinh (1 / Real.sinh (Classes.length Γ c.val / 2))) :
    let U := componentImage Γ F v
    ∃ b : Bool,
      (∀ p : Plane, |p.1| < Real.arsinh (1 / Real.sinh (Classes.length Γ c.val / 2)) →
        p.1 ≠ 0 →
        (OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c.val).symm p) ∈ U ↔
          decide (p.1 < 0) = b)) ∧
      {x ∈ U | infDist x Uᶜ < 1} =
        OrbitSurface.projection Γ '' ((actualPrimitiveFermiChart Γ c.val).symm ''
          ((if b then Ioo (-1) 0 else Ioo 0 1) ×ˢ Ico (0 : ℝ) 1)) := by
  dsimp only
  let U := componentImage Γ F v
  have hU : IsOpen U := componentImage_open Γ F v
  have hUn : U.Nonempty :=
    ⟨_,_,mem_cutComponent Γ F (GlobalFactory.lift Γ F v) (lift_mem Γ F v),rfl⟩
  have hTraceN : (Classes.trace Γ c.val).Nonempty := ⟨_,_,mem_range_self (0 : ℝ),rfl⟩
  have hFrontN : (frontier U).Nonempty := hFront.symm ▸ hTraceN
  have hClosed : IsClosed (Classes.trace Γ c.val) := hFront ▸ isClosed_frontier
  obtain ⟨b,hInside⟩ := actual_one_boundary_pants_inward_half Γ F hs hd v c hOne hFront
  let slab : Set ℝ := if b then Ioo (-1) 0 else Ioo 0 1
  refine ⟨b,hInside,Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxU,hxD⟩
    have hDist := cutoff_inward_frontier_distance Γ hU hUn hFrontN hxU
    rw [hFront] at hDist
    have hxC : x ∈ classCollar Γ c.val := by
      change infDist x (Classes.trace Γ c.val) < _
      exact (hDist ▸ hxD).trans hWidth
    obtain ⟨p,hp,hpx⟩ := actual_class_collar_coordinates Γ c.val x hxC
    have hRad := actual_short_waist_radial_distance Γ c.val (hs c.val c.property) p hp
    rw [hpx, ← hDist] at hRad
    have hp₀ : p.1 ≠ 0 := by
      intro hpZ
      have hTr := hRad
      rw [hpZ,abs_zero,hDist] at hTr
      have hMem := (hClosed.mem_iff_infDist_zero hTraceN).mpr hTr
      have hFx : x ∈ frontier U := hFront.symm ▸ hMem
      rw [hU.frontier_eq] at hFx
      exact hFx.2 hxU
    have hb := (hInside p hp hp₀).mp (hpx.symm ▸ hxU)
    have hpAbs : |p.1| < 1 := hRad ▸ hxD
    have hpS : p.1 ∈ slab := by
      cases b
      · have hNonneg : 0 ≤ p.1 := le_of_not_gt (decide_eq_false_iff_not.mp hb)
        simp only [slab, Bool.false_eq_true, ite_false, mem_Ioo]
        exact ⟨lt_of_le_of_ne hNonneg hp₀.symm, (le_abs_self _).trans_lt hpAbs⟩
      · have hNeg : p.1 < 0 := of_decide_eq_true hb
        simp only [slab, ite_true]
        exact ⟨(abs_lt.mp hpAbs).1, hNeg⟩
    change x ∈ OrbitSurface.projection Γ '' ((actualPrimitiveFermiChart Γ c.val).symm ''
      (slab ×ˢ Ico (0 : ℝ) 1))
    rw [← actual_primitive_fermi_period_cell_saturation Γ c.val slab]
    exact ⟨_,⟨p,⟨hpS,mem_univ _⟩,rfl⟩,hpx⟩
  · rintro x ⟨_,⟨p,hp,rfl⟩,rfl⟩
    have hRad : |p.1| < 1 ∧ p.1 ≠ 0 ∧ decide (p.1 < 0) = b := by
      cases b
      · change p ∈ Ioo 0 1 ×ˢ Ico (0 : ℝ) 1 at hp
        exact ⟨by rw [abs_of_pos hp.1.1]; exact hp.1.2, hp.1.1.ne',
          decide_eq_false (not_lt_of_ge hp.1.1.le)⟩
      · change p ∈ Ioo (-1) 0 ×ˢ Ico (0 : ℝ) 1 at hp
        exact ⟨abs_lt.mpr ⟨hp.1.1,hp.1.2.trans zero_lt_one⟩,hp.1.2.ne, decide_eq_true hp.1.2⟩
    have hu := (hInside p (hRad.1.trans hWidth) hRad.2.1).mpr hRad.2.2
    refine ⟨hu, ?_⟩
    rw [cutoff_inward_frontier_distance Γ hU hUn hFrontN hu, hFront,
      actual_short_waist_radial_distance Γ c.val (hs c.val c.property) p (hRad.1.trans hWidth)]
    exact hRad.1

/-- The actual width-one distance cutoff loses at most the exact inward
half-collar area from the full area of its pants. -/
theorem actual_short_pants_exact_cutoff_mass_lower (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (v : Components Γ F) (c : F)
    (hOne : Nat.card (ConnectedComponents (boundary (groupAt Γ F v)
      (pieceDomain Γ F (GlobalFactory.lift Γ F v)))) = 1)
    (hFront : frontier (componentImage Γ F v) = Classes.trace Γ c.val)
    (hWidth : 1 < Real.arsinh (1 / Real.sinh (Classes.length Γ c.val / 2)))
    (hArea : OrbitSurface.area Γ (componentImage Γ F v) = ENNReal.ofReal (2 * Real.pi)) :
    let U := componentImage Γ F v
    let f (x : OrbitSurface Γ) := min 1 (infDist x Uᶜ)
    ENNReal.ofReal (2 * Real.pi - Classes.length Γ c.val * Real.sinh 1) ≤
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂OrbitSurface.area Γ := by
  dsimp only
  let U := componentImage Γ F v
  let μ := OrbitSurface.area Γ
  let ell := Classes.length Γ c.val
  let k := ell * Real.sinh 1
  let A := {x ∈ U | infDist x Uᶜ < 1}
  have hU : IsOpen U := componentImage_open Γ F v
  have hA : IsOpen A := hU.inter (isOpen_lt (continuous_infDist_pt _) continuous_const)
  obtain ⟨b,_,hActive⟩ := actual_short_pants_cutoff_active_band Γ F hs hd v c hOne hFront hWidth
  let slab : Set ℝ := if b then Icc (-1) 0 else Icc 0 1
  let S := OrbitSurface.projection Γ '' ((actualPrimitiveFermiChart Γ c.val).symm ''
    (slab ×ˢ Ico (0 : ℝ) 1))
  have hAS : A ⊆ S := by
    change A = _ at hActive
    rw [hActive]
    apply image_mono (image_mono (prod_mono ?_ Subset.rfl))
    cases b <;> exact Ioo_subset_Icc_self
  have hCell (lo hi : ℝ) (hlo : lo ≤ hi) (hwidth : ∀ r ∈ Icc lo hi, |r| <
      Real.arsinh (1 / Real.sinh (ell / 2))) :
      μ (OrbitSurface.projection Γ '' ((actualPrimitiveFermiChart Γ c.val).symm ''
        (Icc lo hi ×ˢ Ico (0 : ℝ) 1))) =
        ENNReal.ofReal (ell * (Real.sinh hi - Real.sinh lo)) := by
    let u := Classes.representative Γ c.val
    let γ := (deckEquiv Γ).symm u.deck
    have hdeck : u.deck = deckEquiv Γ γ :=
      ((deckEquiv Γ).apply_symm_apply u.deck).symm
    have hγ := representedAxis_hyperbolic Γ u γ hdeck
    have hLen : ell = translationLength γ :=
      representedAxis_period_eq Γ u γ hdeck
    have h := actual_simple_closed_radial_cell_area Γ (primitiveLoop Γ u)
      (primitiveLoop_simple_of_period_inj Γ u (hs c.val c.property))
      (primitiveLift Γ u) (fun _ => rfl) γ (primitiveLift_endpoints Γ u) hγ lo hi hlo
      (by rwa [← hLen])
    rw [← hLen] at h
    exact h
  have hS : μ S = ENNReal.ofReal k := by
    cases b
    · have h := hCell 0 1 zero_le_one (fun r hr =>
        (abs_le.mpr ⟨(show (-1 : ℝ) ≤ 0 by norm_num).trans hr.1,hr.2⟩).trans_lt hWidth)
      simpa only [S,slab,Bool.false_eq_true,ite_false,Real.sinh_zero,sub_zero,k] using h
    · have h := hCell (-1) 0 (by norm_num) (fun r hr =>
        (abs_le.mpr ⟨hr.1,hr.2.trans zero_le_one⟩).trans_lt hWidth)
      simpa only [S,slab,ite_true,Real.sinh_zero,Real.sinh_neg,sub_neg_eq_add,zero_add,k] using h
  have hLoss : μ A ≤ ENNReal.ofReal k := (measure_mono hAS).trans_eq hS
  have hPlateau : ∀ x ∈ U \ A, min 1 (infDist x Uᶜ) = 1 := by
    intro x hx
    exact min_eq_left (le_of_not_gt (fun h => hx.2 ⟨hx.1,h⟩))
  have hPart : μ U ≤ μ (U \ A) + μ A := by
    apply le_trans (measure_mono ?_) (measure_union_le _ _)
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  have hRest : μ (U \ A) ≠ ⊤ := ne_top_of_le_ne_top (by rw [hArea]; exact ENNReal.ofReal_ne_top)
    (measure_mono sdiff_subset)
  have hAF : μ A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLoss
  have hk : 0 ≤ k := mul_nonneg (Classes.length_pos Γ c.val).le (by positivity)
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hRest,hAF⟩) hPart
  rw [hArea,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_add hRest hAF] at hReal
  have hkReal : (μ A).toReal ≤ k := by
    simpa only [ENNReal.toReal_ofReal hk] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hLoss
  have hMass : ENNReal.ofReal (2 * Real.pi - k) ≤ μ (U \ A) := by
    rw [← ENNReal.ofReal_toReal hRest]
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hInt : μ (U \ A) = ∫⁻ x in U \ A, ENNReal.ofReal ((min 1 (infDist x Uᶜ)) ^ 2) ∂μ := by
    have he : ∀ᵐ x ∂μ.restrict (U \ A), ENNReal.ofReal ((min 1 (infDist x Uᶜ)) ^ 2) = 1 := by
      filter_upwards [ae_restrict_mem (hU.measurableSet.diff hA.measurableSet)] with x hx
      rw [hPlateau x hx]
      norm_num
    rw [lintegral_congr_ae he,lintegral_const,one_mul,Measure.restrict_apply_univ]
  exact hMass.trans (hInt.trans_le (lintegral_mono' Measure.restrict_le_self le_rfl))

end WP.V5.Spectral.ShortPantsResidual
