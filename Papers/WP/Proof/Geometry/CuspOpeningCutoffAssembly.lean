import Papers.WP.Proof.Geometry.CuspOpeningTileAssembly
import Papers.WP.Proof.Geometry.CuspOpeningLipschitzTileEnergy

/-! Formula (O.2) on the same old and opened quotients from their
actual common tile realization. Only geometric input remains: the
original opening chart must supply the stipulated closed tile and
boundary incidences. Neither a global energy inequality nor a weak
gradient or area estimate of the output is stipulated. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem native_opening_wedge_physical_costs :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (L : ℝ), 0 < L → ∀ (Y : ℝ), 1 < Y → L*Y ≤ ε →
    ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
      (φ : OrbitSurface Γ → ℝ) (M : NNReal), LipschitzWith M φ →
      (∀ y ≥ Y, ∀ hy : 0 < y, φ (OrbitSurface.projection Γ (openingRailPoint 0 y hy)) = 1) →
      let d := openingStrength L
      ∀ F : Plane → ℝ,
      EqOn F (fun p => wedgeInterpolation d (logOpeningTrace (oldQuotientRailTrace Γ φ)) p.1 p.2)
        (Prod.swap ⁻¹' openingRetainedWedge d) →
      volume (nativeOpeningWedge d) ≤ ENNReal.ofReal (C*L) ∧
      actualWeakPieceEnergy (nativeOpeningWedge d)
        (fun p => ((lineDeriv ℝ F p (1,0):ℝ):ℂ))
        (fun p => ((lineDeriv ℝ F p (0,1):ℝ):ℂ)) ≤ ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y) := by
  obtain ⟨ε₀,C,hε₀,hC,hCost⟩ := opening_retained_wedge_physical_costs
  obtain ⟨ε₁,A,hε₁,hA,hGeom⟩ := opening_local_smallness_at_physical_length
  refine ⟨min ε₀ ε₁,C,lt_min hε₀ hε₁,hC,?_⟩
  intro L hL Y hY hSmall Γ hΓ φ M hφ hHigh d F hF
  obtain ⟨_,hArea,hEnergy⟩ := hCost L hL Y hY (hSmall.trans (min_le_left _ _)) Γ φ M hφ hHigh
  obtain ⟨_,_,_,hDR,_,_⟩ := hGeom L hL Y hY (hSmall.trans (min_le_right _ _))
  rw [native_opening_wedge_area_eq,
    native_opening_wedge_pasted_energy_eq (openingStrength_pos hL) hDR
      (oldQuotientRailTrace_lipschitz Γ hφ) F hF]
  exact ⟨hArea,hEnergy⟩

/-- The original (O.2) analytic conclusion from a common native tile
realization: continuous cutoff, unit plateau on an open neighborhood,
true weak gradient, and the original support-area and energy costs.
The complete opened quotient is used for distributional testing, while
the L² norm is taken on its finite-area convex core. -/
theorem original_opening_cutoff_from_common_tiles :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (I J : Type*) [Fintype I],
    ∀ (L : ℝ), 0 < L → ∀ (Y : ℝ), 1 < Y → L*Y ≤ ε →
    ∀ (Γ Γ' : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      [DiscreteTopology Γ'] [IsCancelSMul Γ' ℍ]
      (φ : OrbitSurface Γ → ℝ) (M : NNReal), LipschitzWith M φ →
      (∀ y ≥ Y, ∀ hy : 0 < y, φ (OrbitSurface.projection Γ (openingRailPoint 0 y hy)) = 1) →
    ∀ (gx gy : Plane → ℂ), IsWeakGradient Γ (fun q => (φ q:ℂ)) gx gy →
    ∀ (tile : J → Set Plane) (f : J → Plane → ℝ)
      (hCov : ∀ p ∈ upperPlane, ∃ j, p ∈ tile j)
      (_hAgree : ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p)
      (_hMove : ∀ (γ : Γ') (i : J), ∃ j, ∀ z : ℍ, (z.re,z.im) ∈ tile i →
        ((γ • z).re,(γ • z).im) ∈ tile j ∧ f j ((γ • z).re,(γ • z).im) = f i (z.re,z.im)),
      (∀ K : Set Plane, IsCompact K → Convex ℝ K → K ⊆ upperPlane →
        ∃ (s : Finset J) (A : NNReal), (∀ p ∈ K, ∃ j ∈ s, p ∈ tile j) ∧
          (∀ j ∈ s, IsClosed (K ∩ tile j)) ∧
          (∀ j ∈ s, LipschitzOnWith A (f j) (K ∩ tile j))) →
      (∀ p ∈ upperPlane, ∀ j, p ∈ tile j → f j p ∈ Icc (0:ℝ) 1) →
    ∀ (K B : Set (OrbitSurface Γ')), OrbitSurface.area Γ' K < ⊤ →
    ∀ (U : Set ℍ), IsOpen U → B ⊆ OrbitSurface.projection Γ' '' U →
      (∀ z ∈ U, ∀ j, (z.re,z.im) ∈ tile j → f j (z.re,z.im) = 1) →
    ∀ (S : I → Set ℍ), (∀ i, MeasurableSet (S i)) →
    ∀ (A : I → SL(2,ℝ)),
      (∀ i, InjOn (OrbitSurface.projection Γ) (S i)) →
      (∀ i, InjOn (OrbitSurface.projection Γ') ((fun z : ℍ => A i • z) '' S i)) →
      (Pairwise fun i j => Disjoint (OrbitSurface.projection Γ '' S i)
        (OrbitSurface.projection Γ '' S j)) →
    ∀ (O : I → Set Plane), (∀ i, IsOpen (O i)) → (∀ i, O i ⊆ upperPlane) →
      (∀ i, ∀ z ∈ S i, (z.re,z.im) ∈ O i) →
    ∀ (E : Set Plane), IsOpen E → E ⊆ upperPlane →
    let F := openingPastedLift tile f hCov
    let d := openingStrength L
    let W := nativeOpeningWedge d
    (∀ i, EqOn (planeLift Γ (fun q => (φ q:ℂ)) ∘ moebiusPlane (A i)⁻¹)
      (fun p => (F p:ℂ)) (framedOpenSet (A i) (O i))) →
    EqOn F (fun p => wedgeInterpolation d (logOpeningTrace (oldQuotientRailTrace Γ φ)) p.1 p.2)
      (Prod.swap ⁻¹' openingRetainedWedge d) →
    EqOn F 1 E →
    InjOn (OrbitSurface.projection Γ') W →
    (∀ᵐ q ∂ OrbitSurface.area Γ', q ∈ K →
      q ∈ OrbitSurface.projection Γ' '' W ∨ q ∈
        ⋃ i, OrbitSurface.projection Γ' '' ((fun z : ℍ => A i • z) '' S i)) →
    (∀ᵐ z : ℍ ∂volume, (z.re,z.im) ∈ E ∨
      OrbitSurface.projection Γ' z ∈ OrbitSurface.projection Γ' '' W ∨
      OrbitSurface.projection Γ' z ∈
        ⋃ i, OrbitSurface.projection Γ' '' ((fun x : ℍ => A i • x) '' S i)) →
      ∃ (φL : OrbitSurface Γ' → ℝ) (Gx Gy : Plane → ℂ),
        Continuous φL ∧ LocallyLipschitzOn upperPlane (originalRealLift Γ' φL) ∧
        (∀ q, φL q ∈ Icc (0:ℝ) 1) ∧
        (∃ V : Set (OrbitSurface Γ'), IsOpen V ∧ B ⊆ V ∧ EqOn φL 1 V) ∧
        MemLp (fun q => (φL q:ℂ)) 2 ((OrbitSurface.area Γ').restrict K) ∧
        IsWeakGradient Γ' (fun q => (φL q:ℂ)) Gx Gy ∧
        weakEnergy Γ' (fun q => (φL q:ℂ)) ≤
          weakEnergy Γ (fun q => (φ q:ℂ)) + ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y) ∧
        OrbitSurface.area Γ' (K ∩ {q | φL q ≠ 0}) ≤
          OrbitSurface.area Γ {q | φ q ≠ 0} + ENNReal.ofReal (C*L) ∧
        ∀ z : ℍ, φL (OrbitSurface.projection Γ' z) = F (z.re,z.im) := by
  obtain ⟨ε,C,hε,hC,hCosts⟩ := native_opening_wedge_physical_costs
  refine ⟨ε,C,hε,hC,?_⟩
  intro I J _ L hL Y hY hSmall Γ Γ' hΓ hΓfree hΓ' hΓ'free φ M hφ hHigh gx gy hOld
    tile f hCov hAgree hMove hLocal hRange K B hKF U hU hBU hPlateau
    S hS A hInj hInj' hDis O hO hUp hSO E hE hEU F d W hSame hWedge hExterior hWInj hCoverK hCoverE
  let φL := openingPastedQuotient Γ' tile f hCov hAgree hMove
  let Gx (p : Plane) := ((lineDeriv ℝ F p (1,0):ℝ):ℂ)
  let Gy (p : Plane) := ((lineDeriv ℝ F p (0,1):ℝ):ℂ)
  let u (q : OrbitSurface Γ) := (φ q:ℂ)
  let v (q : OrbitSurface Γ') := (φL q:ℂ)
  have hCont : Continuous φL := continuous_opening_pasted_quotient Γ' tile f hCov hAgree hMove hLocal
  have hv : IsWeakGradient Γ' v Gx Gy :=
    opening_pasted_quotient_weak_gradient Γ' tile f hCov hAgree hMove hLocal
  have hRange' := opening_pasted_quotient_range Γ' tile f hCov hAgree hMove hRange
  have hlift : EqOn (planeLift Γ' v) (fun p => (F p:ℂ)) upperPlane := by
    intro p hp
    let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
    change planeLift Γ' v (z.re,z.im) = (F (z.re,z.im):ℂ)
    rw [actual_planeLift_projection]
    exact congrArg Complex.ofReal (opening_pasted_quotient_projection Γ' tile f hCov hAgree hMove z)
  have hSame' (i : I) : EqOn (planeLift Γ u ∘ moebiusPlane (A i)⁻¹)
      (planeLift Γ' v) (framedOpenSet (A i) (O i)) :=
    (hSame i).trans (hlift.mono inter_subset_left).symm
  have hConst : EqOn (planeLift Γ' v) (fun _ => (1:ℂ)) E := by
    intro p hp
    rw [hlift (hEU hp)]
    change (F p:ℂ) = 1
    have h : F p = 1 := hExterior hp
    rw [h,Complex.ofReal_one]
  have hSameA (i : I) (z : ℍ) (hz : z ∈ S i) :
      v (OrbitSurface.projection Γ' (A i • z)) = u (OrbitSurface.projection Γ z) := by
    have ht : moebiusPlane (A i)⁻¹ ((A i • z).re,(A i • z).im) = (z.re,z.im) := by
      rw [moebiusPlane_actual,inv_smul_smul]
    have hp : ((A i • z).re,(A i • z).im) ∈ framedOpenSet (A i) (O i) := by
      refine ⟨(A i • z).im_pos,?_⟩
      simp only [Set.mem_preimage,ht]
      exact hSO i z hz
    have h := hSame' i hp
    simp only [Function.comp_apply,ht,actual_planeLift_projection] at h
    exact h.symm
  have hW : MeasurableSet W := (isOpen_nativeOpeningWedge d).measurableSet
  obtain ⟨hArea,hEnergy⟩ := hCosts L hL Y hY hSmall Γ φ M hφ hHigh F hWedge
  have hLocalReal : LocallyLipschitzOn upperPlane (originalRealLift Γ' φL) := by
    have hLp := locallyLipschitzOn_opening_pasted_lift tile f hCov hAgree hLocal
    have he : EqOn (originalRealLift Γ' φL) F upperPlane := by
      intro p hp
      let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
      change originalRealLift Γ' φL (z.re,z.im) = F (z.re,z.im)
      rw [old_opening_plane_lift_projection]
      exact opening_pasted_quotient_projection Γ' tile f hCov hAgree hMove z
    intro p hp
    obtain ⟨D,V,hV,hLip⟩ := hLp hp
    refine ⟨D,V ∩ upperPlane,inter_mem hV self_mem_nhdsWithin,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    rw [he hx.2,he hy.2]
    exact hLip.dist_le_mul (x:=x) hx.1 (y:=y) hy.1
  refine ⟨φL,Gx,Gy,hCont,hLocalReal,hRange',?_,?_,hv,?_,?_,?_⟩
  · exact ⟨OrbitSurface.projection Γ' '' U,
      (OrbitSurface.isOpenQuotientMap_projection Γ').isOpenMap U hU,hBU,
      opening_pasted_quotient_eq_one_on_projected Γ' tile f hCov hAgree hMove hPlateau⟩
  · let μ := (OrbitSurface.area Γ').restrict K
    let _ : IsFiniteMeasure μ := ⟨by simpa [μ] using hKF⟩
    apply MemLp.of_bound (f:=v) (μ:=μ) (Complex.continuous_ofReal.comp hCont).aestronglyMeasurable 1
    exact Eventually.of_forall fun q => by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hRange' q).1]
      exact (hRange' q).2
  · let F₀ := originalRealLift Γ φ
    let gx₀ (p : Plane) := ((lineDeriv ℝ F₀ p (1,0):ℝ):ℂ)
    let gy₀ (p : Plane) := ((lineDeriv ℝ F₀ p (0,1):ℝ):ℂ)
    have hOld₀ : IsWeakGradient Γ u gx₀ gy₀ := old_opening_plane_lift_weak_gradient Γ hφ
    have hIdentity (i : I) : actualWeakPieceEnergy ((fun z : ℍ => A i • z) '' S i) Gx Gy =
        actualWeakPieceEnergy (S i) gx₀ gy₀ := by
      apply actual_opening_unchanged_lipschitz_tile_energy Γ φ hφ (A i) (hO i)
        (S i) (hS i) (hSO i) F
      intro p hp
      have hg : moebiusPlane (A i)⁻¹ p ∈ upperPlane :=
        moebiusPlane_maps_upper _ hp.1
      have h := (old_opening_plane_lift_eq_weak_planeLift Γ φ hg).trans (hSame i hp)
      exact Complex.ofReal_injective h
    have hOldInv (γ : Γ) (z : ℍ) : F₀ ((γ • z).re,(γ • z).im) = F₀ (z.re,z.im) := by
      change originalRealLift Γ φ ((γ • z).re,(γ • z).im) = originalRealLift Γ φ (z.re,z.im)
      rw [old_opening_plane_lift_projection,old_opening_plane_lift_projection,OrbitSurface.projection_smul]
    have hCovOld := opening_line_energy_density_deck_invariant Γ F₀ hOldInv
      (old_opening_plane_lift_ae_differentiableAt Γ hφ)
    have hCovNew := opening_line_energy_density_deck_invariant Γ' F
      (opening_pasted_lift_deck_invariant Γ' tile f hCov hAgree hMove)
      (opening_pasted_lift_ae_differentiableAt tile f hCov hAgree hLocal)
    have hWhole := actual_opening_tile_gradientEnergy_le_of_tile_comparison Γ Γ' S hS A
      hInj hInj' hDis u v gx₀ gy₀ Gx Gy hOld₀ hv hCovOld hCovNew hIdentity
      W hW hWInj E hE hEU 1 hConst hCoverE
    rw [weakEnergy_eq_gradientEnergy Γ' hv,weakEnergy_eq_gradientEnergy Γ hOld]
    rw [gradientEnergy_eq_of_weak_gradients Γ hOld₀ hOld] at hWhole
    exact hWhole.trans (add_le_add le_rfl hEnergy)
  · have h := actual_opening_tile_support_area_le Γ Γ' S hS A hInj hInj' hDis u v
      (Complex.continuous_ofReal.comp hφ.continuous) hSameA W hW hWInj K hCoverK
    have hZ : {q : OrbitSurface Γ | u q ≠ 0} = {q | φ q ≠ 0} := by
      ext q
      change ((φ q:ℂ) ≠ 0) ↔ φ q ≠ 0
      exact not_congr Complex.ofReal_eq_zero
    have hZ' : {q : OrbitSurface Γ' | v q ≠ 0} = {q | φL q ≠ 0} := by
      ext q
      change ((φL q:ℂ) ≠ 0) ↔ φL q ≠ 0
      exact not_congr Complex.ofReal_eq_zero
    rw [hZ,hZ'] at h
    exact h.trans (add_le_add le_rfl hArea)
  · exact opening_pasted_quotient_projection Γ' tile f hCov hAgree hMove

end WP.V5.CuspOpening
