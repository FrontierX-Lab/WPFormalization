import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiTerminalSeparatedMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiTerminalFlatMargins
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiTerminalCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalOuterFermiSeamAssembly
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalRenderedMotion

/-! Terminal placement of the whole literal original outer Fermi
contour, including the original period and its protected companions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem original_fermi_positive_drift_angle_surjective
    {Γ : Subgroup SL(2, ℝ)} (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (q : ℝ → ℍ) (hq : Continuous q) (hDeck : ∀ t, q (t+1) = γ • q t) :
    Surjective (fun t => (originalFermiSecantChart (conjugator γ hγ) (q t)).re) := by
  let P := conjugator γ hγ
  let d := originalFermiSecantChart P
  let θ (t : ℝ) := (d (q t)).re
  let L := translationLength (γ : SL(2, ℝ))
  have hL : 0 < L := translationLength_pos _ hγ
  have hθ : Continuous θ := Complex.continuous_re.comp (d.continuous.comp hq)
  have hθn (n : ℤ) : θ n = θ 0+(n : ℝ)*L := by
    have he : q n = ((γ : SL(2, ℝ))^n) • q 0 := by
      have hp := original_lift_deck_period_zpow q γ hDeck n 0
      change q (0+(n : ℝ)) = ((γ^n : Γ) : SL(2, ℝ)) • q 0 at hp
      simpa only [zero_add,Subgroup.coe_zpow] using hp
    change (d (q n)).re = (d (q 0)).re+(n : ℝ)*L
    rw [he]
    have h := congrArg Complex.re (original_fermi_secant_chart_deck_zpow (γ : SL(2, ℝ)) hγ (q 0) n)
    simpa only [Complex.add_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] using h
  intro s
  let n : ℤ := ⌊(s-θ 0)/L⌋
  have hn₀ : (n : ℝ)*L ≤ s-θ 0 := (le_div_iff₀ hL).mp (Int.floor_le _)
  have hn₁ : s-θ 0 < ((n : ℝ)+1)*L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  have hθn₁ : θ ((n : ℝ)+1) = θ 0+((n : ℝ)+1)*L := by simpa only [Int.cast_add,Int.cast_one] using hθn (n+1)
  have hs : s ∈ Icc (θ (n : ℝ)) (θ ((n : ℝ)+1)) := by
    rw [hθn n,hθn₁]
    exact ⟨by linarith,by linarith⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (n : ℝ) ≤ n+1 by linarith) hθ.continuousOn hs
  exact ⟨t,ht⟩

private theorem closed_round_reference_lies_in_outer_jordan {J : Set Plane} (hJ : IsJordanCurve J)
    (hOrigin : (0 : Plane) ∈ inside J) {r : ℝ} (hr : 0 < r)
    (hOuter : ∀ x ∈ J, r < ‖x‖) : closedBall (0 : Plane) r ⊆ inside J := by
  have hSep := jordan_curve_theorem hJ
  have hCover : closedBall (0 : Plane) r ⊆ inside J ∪ outside J := by
    rw [inside_union_outside]
    intro x hx hj
    exact (hOuter x hj).not_ge (by simpa only [mem_closedBall,dist_zero_right] using hx)
  apply (((convex_closedBall (0 : Plane) r).isPreconnected).subset_or_subset
    hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hCover).resolve_right
  intro ho
  exact disjoint_left.mp disjoint_inside_outside hOrigin (ho (mem_closedBall_self hr.le))

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Place an entire original regular outer Fermi contour on its exact
physical parallel. The compact smooth motion retains its original deck,
fixes the prescribed family, and attains every point of the target lift. -/
theorem exists_actual_original_outer_fermi_parallel_placement {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R : ℝ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun x => (q x : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1) :
    let P := conjugator γ hγ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_fermi_jordan_rendering γ hγ
    let render (w : ℝ → ℍ) (t : ℝ) := (e (πK (w t))).val
    let B (w : ℝ → ℍ) := (fun x : OrbitSurface K => (e x).val) ⁻¹'
      (closedRegion (range (render w)) \ ball 0 (Real.exp R))
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      B q ⊆ V → (∀ i, Disjoint (fixed i).trace (p '' B q)) →
      IsJordanCurve (range (render q)) → (0 : Plane) ∈ inside (range (render q)) →
      (∀ t, Real.exp R < ‖render q t‖) →
      ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
        (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
        ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
        InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
        ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  let P := conjugator γ hγ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  let e := original_fermi_jordan_rendering γ hγ
  let c (y : OrbitSurface K) := (e y).val
  let render (w : ℝ → ℍ) (t : ℝ) := c (πK (w t))
  let B (w : ℝ → ℍ) := c ⁻¹' (closedRegion (range (render w)) \ ball 0 (Real.exp R))
  let B₀ (w : ℝ → ℍ) := c ⁻¹' (closedRegion (range (render w)) \ closedBall 0 (Real.exp R))
  let d := originalFermiSecantChart P
  let θ (w : ℝ → ℍ) (t : ℝ) := (d (w t)).re
  let ρ (w : ℝ → ℍ) (t : ℝ) := (d (w t)).im
  let L := translationLength (γ : SL(2, ℝ))
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hIV hVIn hBV hProtect hJ hOrigin hOuter
  obtain ⟨s,_,hTrans,hFin⟩ := exists_actual_closed_fermi_ray_with_finite_transverse_contacts
    (γ : SL(2, ℝ)) hγ (fun _ : Unit => q) (fun _ => hq) (fun _ => hDeck) (show (0 : ℝ) < 1 from zero_lt_one)
  have hSmall (w : ℝ → ℍ) : B₀ w ⊆ B w := preimage_mono (sdiff_subset_sdiff_right ball_subset_closedBall)
  obtain ⟨M₁,q₁,t₀,n,hMove₁,hDeck₁,hSmooth₁,hReg₁,hInj₁,hFix₁,hJ₁,hOrigin₁,hOuter₁,hV₁,hProtect₁,
    _,hOnly,hStart,_,hDer,hStrip⟩ := exists_actual_original_outer_fermi_single_seam_motion Δ F z hz
      γ hγ s R f hf q hq hReg hProj hSimple hDeck fixed hNonNull
      V hV hIV hVIn ((hSmall q).trans hBV) (fun i => (hProtect i).mono_right (image_mono (hSmall q)))
      hJ hOrigin hOuter (hTrans ()) (hFin ())
  have hRound : closedBall (0 : Plane) (Real.exp R) ⊆ inside (range (render q)) :=
    closed_round_reference_lies_in_outer_jordan hJ hOrigin (Real.exp_pos R) (by rintro _ ⟨t,rfl⟩; exact hOuter t)
  have hMoved (y : OrbitSurface K) (hy : y ∈ B q₁) : y ∈ B₀ q₁ ∨ y ∈ B q := by
    by_cases he : c y ∈ closedBall (0 : Plane) (Real.exp R)
    · exact Or.inr ⟨Or.inr (hRound he),hy.2⟩
    · exact Or.inl ⟨hy.1,he⟩
  have hBV₁ : B q₁ ⊆ V := fun y hy => (hMoved y hy).elim (fun h => hV₁ h) (fun h => hBV h)
  have hBP₁ (i : ι) : Disjoint (fixed i).trace (p '' B q₁) := by
    apply disjoint_left.mpr
    rintro _ hi ⟨y,hy,rfl⟩
    exact (hMoved y hy).elim (fun h => disjoint_left.mp (hProtect₁ i) hi (mem_image_of_mem p h))
      (fun h => disjoint_left.mp (hProtect i) hi (mem_image_of_mem p h))
  have hAngles : θ q₁ t₀ = s+(n : ℝ)*L := hStart
  have hEnter (t : ℝ) (ht : t ∈ Ioo t₀ (t₀+1)) : θ q₁ t₀ < θ q₁ t := by
    rw [hAngles]
    exact (hStrip ht).1
  obtain ⟨D,M₂,q₂,l,u,v,h,hlu,hu₀,hv₀,hvh,hShort,hD,hDProj,hDProtect,
    hSupp₂,hFix₂,hMove₂,hDeck₂,hSmooth₂,hReg₂,hInj₂,hTheta₂,hInV₂,hMono,hLV,hFlat,hFlat',hActive⟩ :=
    exists_actual_outer_fermi_motion_to_exact_flat_margins γ hγ s R q₁ hSmooth₁ hReg₁ hDeck₁ hInj₁ fixed t₀ n
      V hV hIV hVIn hBV₁ hBP₁ hJ₁ hOrigin₁ hOuter₁ hOnly hStart hDer hEnter
  have hThetaEq (t : ℝ) : θ q₂ t = θ q₁ t := hTheta₂ t
  have hLVOld : θ q₁ v < θ q₁ (u+1) := hLV
  have hLVNew : θ q₂ v < θ q₂ (u+1) := by rw [hThetaEq,hThetaEq]; exact hLVOld
  have hLeft : v < u+1 := by linarith only [hvh,hShort,hlu]
  have hRight : u+1 < v+1 := by linarith only [hu₀,hv₀]
  have hρPer (w : ℝ → ℍ) (hw : ∀ t, w (t+1) = γ • w t) : Periodic (ρ w) 1 := by
    intro t
    have he := congrArg Complex.im (original_fermi_secant_chart_periodic_lift_step (γ : SL(2, ℝ)) hγ w hw t)
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using he
  have hθStep (w : ℝ → ℍ) (hw : ∀ t, w (t+1) = γ • w t) (t : ℝ) : θ w (t+1) = θ w t+L := by
    have he := congrArg Complex.re (original_fermi_secant_chart_periodic_lift_step (γ : SL(2, ℝ)) hγ w hw t)
    simpa only [Complex.add_re,Complex.ofReal_re] using he
  have hRad₂ (t : ℝ) : R ≤ ρ q₂ t := by
    obtain ⟨τ,hτ,he⟩ := (hρPer q₂ hDeck₂).exists_mem_Ico zero_lt_one t u
    rw [he]
    by_cases hv : τ ≤ v
    · exact (hFlat τ ⟨hτ.1,hv⟩).ge
    · exact (hActive τ ⟨lt_of_not_ge hv,hτ.2⟩).le
  have hExponential₁ (t : ℝ) : Real.exp R ≤ ‖render q₁ t‖ := (hOuter₁ t).le
  let q₂' (t : ℝ) := M₂.coverLift (1,q₁ t)
  have hLiftedShell : IsJordanCurve (range (render q₂')) ∧ (0 : Plane) ∈ inside (range (render q₂')) ∧
      B q₂' ⊆ V ∧ (∀ i, Disjoint (fixed i).trace (p '' B q₂')) :=
    actual_cut_motion_retains_closed_rendered_shell γ M₂ D hD hSupp₂ q₁ (Real.exp R)
      (fun i => (fixed i).trace) hDProtect e V hV hIV hDProj hJ₁ hOrigin₁ hExponential₁ hBV₁ hBP₁
  have hQ₂Cover : q₂ = q₂' := funext hMove₂
  rw [←hQ₂Cover] at hLiftedShell
  obtain ⟨hJ₂,hOrigin₂,hBV₂,hBP₂⟩ := hLiftedShell
  have hP (x : ℍ) : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ (Subgroup.zpowers_le.mpr γ.property) x
  let γK : K := ⟨γ,Subgroup.mem_zpowers _⟩
  have hPer₂ : Periodic (render q₂) 1 := by
    intro t
    change c (πK (q₂ (t+1))) = c (πK (q₂ t))
    rw [hDeck₂]
    exact congrArg c (OrbitSurface.projection_smul K γK (q₂ t))
  have hInjR : InjOn (render q₂) (Ico (0 : ℝ) 1) := by
    let hc : Injective c := Subtype.val_injective.comp e.injective
    intro x hx y hy he
    exact hInj₂ hx hy ((hP _).symm.trans ((congrArg p (hc he)).trans (hP _)))
  have hActiveInj : InjOn q₂ (Icc v (u+1)) := by
    intro x hx y hy he
    exact original_periodic_curve_injOn_short (render q₂) hPer₂ hInjR hRight hx hy (congrArg (c ∘ πK) he)
  have hActiveSlit (t : ℝ) (ht : t ∈ Icc v (u+1)) : θ q₂ t ∈ Ioo (θ q₁ t₀) (θ q₁ t₀+L) := by
    have h' : t ∈ Ioo t₀ (t₀+1) := ⟨hv₀.trans_le ht.1,by linarith only [ht.2,hu₀]⟩
    have hAng : θ q₂ t = θ q₁ t := hTheta₂ t
    rw [hAng,hAngles]
    exact hStrip h'
  have hAway (t : ℝ) (ht : t ∈ Ioo (u+1) (v+1)) :
      ρ q₂ t = R ∧ θ q₂ (u+1) < θ q₂ t ∧ θ q₂ t < θ q₂ v+L := by
    have ht' : t-1 ∈ Ioo u v := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have ht'' : t-1 ∈ Icc l h := ⟨(hlu.trans ht'.1).le,(ht'.2.trans hvh).le⟩
    have hθt : θ q₁ t = θ q₁ (t-1)+L := by simpa only [sub_add_cancel] using hθStep q₁ hDeck₁ (t-1)
    refine ⟨hFlat' t (Ioo_subset_Icc_self ht),?_,?_⟩
    · rw [hThetaEq,hThetaEq,hθt,hθStep q₁ hDeck₁]
      linarith only [hMono ⟨hlu.le,(hu₀.trans (hv₀.trans hvh)).le⟩ ht'' ht'.1]
    · rw [hThetaEq,hThetaEq,hθt]
      linarith only [hMono ht'' ⟨(hlu.trans (hu₀.trans hv₀)).le,hvh.le⟩ ht'.2]
  obtain ⟨k,A,U,hK,hAU,hU,hInjU,hUIn,hUFix,hArc,hChord,hRemote⟩ :=
    exists_actual_fermi_terminal_cap_in_original_slit γ hγ (θ q₁ t₀) R q₂
      (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hSmooth₂.continuous) fixed hLeft hRight hActiveInj
      V hV hIV hVIn hBV₂ hInV₂ hBP₂ hJ₂ hOrigin₂ hRad₂ hActiveSlit
      hLVNew
      (hFlat v ⟨(hu₀.trans hv₀).le,le_rfl⟩) (hFlat' (u+1) ⟨le_rfl,hRight.le⟩) hActive hAway
  let E := d.trans complexToPolygonPlane.toHomeomorph
  have hBasePer : Periodic (π ∘ q₂) 1 := by
    intro t
    change π (q₂ (t+1)) = π (q₂ t)
    rw [hDeck₂,OrbitSurface.projection_smul]
  let ε := (v-u)/2
  have hε : 0 < ε := by dsimp only [ε]; linarith only [hu₀,hv₀]
  obtain ⟨A₁,a₁,l₁,c₁,d₁,r₁,b₁,B₁,W,S,hBudgetA,hBudgetB,hAa,hal,hlc,hcu,hvd,hdr,hrb,hbB,hShort',
    hW,hS,hAS,hSW,hWU,hOldU,hOldW,hOldS,hSeparated,hOff,hExterior,hUnbounded⟩ :=
    exists_separated_clean_cap_sheets_and_original_time_windows π (OrbitSurface.continuous_projection Γ) q₂
      (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hSmooth₂.continuous) hBasePer k E A U hU hK hAU
      hLeft hRight hε hArc hRemote
  have hA₁ : u < A₁ := by dsimp only [ε] at hBudgetA; linarith only [hBudgetA,hu₀,hv₀]
  have hB₁ : B₁ < v+1 := by dsimp only [ε] at hBudgetB; linarith only [hBudgetB,hu₀,hv₀]
  have hAv : A₁ < v := hAa.trans (hal.trans (hlc.trans hcu))
  have huB : u+1 < B₁ := hvd.trans (hdr.trans (hrb.trans hbB))
  have hShortInj : InjOn q₂ (Icc A₁ B₁) := by
    intro x hx y hy he
    exact original_periodic_curve_injOn_short (render q₂) hPer₂ hInjR hShort' hx hy (congrArg (c ∘ πK) he)
  let protectedPoints := π ⁻¹' (⋃ i, (fixed i).trace)
  have hFree : Disjoint (π '' protectedPoints) (π '' W) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hUFix i) hi (image_mono hWU hy)
  have hDImage : E '' S = complexToPolygonPlane '' (d '' S) := (image_image complexToPolygonPlane d S).symm
  have hDOpen : IsPreconnected (complexToPolygonPlane '' (d '' S))ᶜ := by
    rw [←hDImage]
    exact hExterior
  have hDUnbounded : ¬ Bornology.IsBounded (complexToPolygonPlane '' (d '' S))ᶜ := by
    rw [←hDImage]
    exact hUnbounded
  have hFlatL (t : ℝ) (ht : t ∈ Icc A₁ v) : ρ q₂ t = R := hFlat t ⟨hA₁.le.trans ht.1,ht.2⟩
  have hFlatR (t : ℝ) (ht : t ∈ Icc (u+1) B₁) : ρ q₂ t = R := hFlat' t ⟨ht.1,ht.2.trans hB₁.le⟩
  have hReA : θ q₂ A₁ < θ q₂ v := by
    rw [hThetaEq,hThetaEq]
    exact hMono ⟨hlu.le.trans hA₁.le,hAv.le.trans hvh.le⟩ ⟨hlu.le.trans (hu₀.trans hv₀).le,hvh.le⟩ hAv
  have hReB : θ q₂ (u+1) < θ q₂ B₁ := by
    rw [hThetaEq,hThetaEq,hθStep q₁ hDeck₁]
    have he : θ q₁ B₁ = θ q₁ (B₁-1)+L := by simpa only [sub_add_cancel] using hθStep q₁ hDeck₁ (B₁-1)
    rw [he]
    have hlt : u < B₁-1 := by linarith only [huB]
    have hlt' : B₁-1 < v := by linarith only [hB₁]
    have h := hMono ⟨hlu.le,(hu₀.trans (hv₀.trans hvh)).le⟩
      ⟨hlu.le.trans hlt.le,hlt'.le.trans hvh.le⟩ hlt
    linarith
  obtain ⟨M₃,G,_,_,hSupp₃,hPlace,hFix₃⟩ := exists_actual_cut_motion_to_fermi_terminal_level_in_separated_sheet
    U W S hU hW hS (subset_closure.trans hSW) hWU hInjU hUIn P q₂ hSmooth₂
    hAa hal hlc hcu hLeft hvd hdr hrb hbB hShortInj (fun t _ => hReg₂ t) hOldU hOldW hOldS hSeparated
    protectedPoints hFree R hFlatL hFlatR hActive hReA hLVNew hReB (hChord.trans (image_mono hAS))
    hDOpen hDUnbounded
  let w (t : ℝ) := M₃.coverLift (1,q₂ t)
  let M := (M₁.followedBy M₂).followedBy M₃
  have hMove (t : ℝ) : w t = M.coverLift (1,q t) := by
    change M₃.coverLift (1,q₂ t) = ((M₁.followedBy M₂).followedBy M₃).coverLift (1,q t)
    rw [CompactCutIsotopy.coverLift_followedBy,CompactCutIsotopy.coverLift_followedBy,←hMove₁,←hMove₂]
  have hWDeck (t : ℝ) : w (t+1) = γ • w t := by
    change M₃.coverLift (1,q₂ (t+1)) = _
    rw [hDeck₂,M₃.coverLift_smul]
  have hWLevel (t : ℝ) : ρ w t = R := by
    obtain ⟨τ,hτ,he⟩ := (hρPer w hWDeck).exists_mem_Ico zero_lt_one t A₁
    rw [he]
    by_cases ht : τ ≤ B₁
    · have hp := congrArg (fun x => (d x).im) (hPlace τ ⟨hτ.1,ht⟩)
      simpa only [d,originalFermiSecantChart_point] using hp
    have hτ' : τ ∈ Icc B₁ (A₁+1) := ⟨le_of_not_ge ht,hτ.2.le⟩
    have hEq : w τ = q₂ τ := hSupp₃ 1 (q₂ τ) (fun h => disjoint_left.mp hOff h ⟨τ,hτ',rfl⟩)
    have hFlatEq : ρ q₂ τ = R := hFlat' τ ⟨huB.le.trans hτ'.1,hτ'.2.trans (by linarith [hAv])⟩
    exact (congrArg (fun x => (d x).im) hEq).trans hFlatEq
  obtain ⟨hw,hwr,hWi⟩ := M₃.regular_endpoint_coverLift q₂ hSmooth₂ hReg₂
  have hThetaSurj := original_fermi_positive_drift_angle_surjective γ hγ
    w (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hw.continuous) hWDeck
  have hOn (t : ℝ) : w t = P • fermiPoint R (θ w t) := by
    apply d.injective
    rw [originalFermiSecantChart_point]
    exact Complex.ext rfl (hWLevel t)
  have hRange : range w = range (fun s : ℝ => P • fermiPoint R s) := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨θ w t,(hOn t).symm⟩
    · rintro ⟨s,rfl⟩
      obtain ⟨t,ht⟩ := hThetaSurj s
      exact ⟨t,ht ▸ hOn t⟩
  refine ⟨M,w,hMove,hWDeck,hw,hwr,hWi _ hInj₂,hRange,?_⟩
  intro i t x hx
  change ((M₁.followedBy M₂).followedBy M₃).coverLift (t,x) = x
  rw [CompactCutIsotopy.coverLift_followedBy,CompactCutIsotopy.coverLift_followedBy,
    hFix₁ i t x hx,hFix₂ i t x hx,hFix₃ t x (mem_iUnion.mpr ⟨i,hx⟩)]

end WP.Spectral.RelativeGeodesic
