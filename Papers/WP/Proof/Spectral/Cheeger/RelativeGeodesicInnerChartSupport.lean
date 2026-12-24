import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularArcMotion

/-! Actual motions supported in an inner sheet of a larger original tracking chart. -/

section

/-! The concrete support rectangle of a small chart displacement can
be narrower than the normal chart used to track its original arc. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Function Set
open scoped ContDiff MatrixGroups NNReal UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- The original cover motion is pointwise fixed outside the actual
support of the displacement, even inside the larger tracking chart. -/
theorem exists_actual_cut_chart_displacement_with_inner_support
    (Ω W : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (χ : OpenPartialHomeomorph ℂ ℂ) (hχSource : χ.source = ((↑) : ℍ → ℂ) '' Ω)
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ ∞ χ z)
    (hχInv : ∀ z ∈ χ.target, ContDiffAt ℝ ∞ χ.symm z)
    (d : ℂ → ℂ) (hd : ContDiff ℝ ∞ d) (c : ℝ≥0) (hc : c < 1) (hLip : LipschitzWith c d)
    (S : Set ℂ) (hS : IsCompact S) (hSTarget : S ⊆ χ.target)
    (hSupport : ∀ z ∉ S, d z = 0)
    (hW : χ.symm '' S ⊆ ((↑) : ℍ → ℂ) '' W)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ (t : unitInterval) x, x ∉ OrbitSurface.projection Γ '' W → A.map t.val x=x) ∧
      (∀ (t : unitInterval) z, z ∈ Ω →
        A.coverLift (t,z) = UpperHalfPlane.ofComplex
          (χ.symm (χ (z : ℂ) + Real.smoothTransition t.val • d (χ (z : ℂ))))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z)=z := by
  obtain ⟨A,hOutside,hMove,_⟩ := exists_actual_cut_smooth_chart_displacement_with_cover
    Ω hΩ hInj hInside χ hχSource hχ hχInv d hd c hc hLip S hS hSTarget hSupport
    ∅ (by simp)
  have hFix (t : unitInterval) (x : OrbitSurface Γ)
      (hx : x ∉ OrbitSurface.projection Γ '' W) : A.map t.val x=x := by
    by_cases hX : x ∈ OrbitSurface.projection Γ '' Ω
    · obtain ⟨z,hz,rfl⟩ := hX
      have hSrc : (z : ℂ) ∈ χ.source := hχSource.symm ▸ mem_image_of_mem _ hz
      have hOut : χ (z : ℂ) ∉ S := by
        intro h
        have hzW := hW (mem_image_of_mem χ.symm h)
        rw [χ.left_inv hSrc] at hzW
        obtain ⟨w,hw,he⟩ := hzW
        exact hx ⟨w,hw,congrArg (OrbitSurface.projection Γ) (UpperHalfPlane.ext he)⟩
      have hZ := hMove t z hz
      rw [hSupport _ hOut,smul_zero,add_zero,χ.left_inv hSrc,UpperHalfPlane.ofComplex_apply] at hZ
      rw [←A.coverLift_projected,hZ]
    exact hOutside t.val x hX
  refine ⟨A,hFix,hMove,?_⟩
  intro t z hz
  exact A.coverLift_eq_self_of_projected_fixed z
    (fun t' => hFix t' _ (disjoint_left.mp hFixed (mem_image_of_mem _ hz))) t

/-- A small zero-normal displacement is supported in a specified inner
rectangle, even when the tracking arc has wider original margins. -/
theorem exists_actual_cut_small_axis_perturbation_with_inner_support
    (Ω W : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (χ : OpenPartialHomeomorph ℂ ℂ) (hχSource : χ.source = ((↑) : ℍ → ℂ) '' Ω)
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ ∞ χ z)
    (hχInv : ∀ z ∈ χ.target, ContDiffAt ℝ ∞ χ.symm z)
    {a b a' b' : ℝ} (q q' : ℝ → ℍ)
    (hQ : q '' Icc a' b' ⊆ Ω) (hQ' : q' '' Icc a' b' ⊆ Ω)
    (hParam : ∀ x ∈ Icc a' b', χ (q x : ℂ) = (x : ℂ))
    (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (K : ℝ≥0) (hLipg : LipschitzWith K g)
    (η : ℝ≥0) (hBound : ∀ x : ℝ, ‖g x‖ ≤ η) (hgOut : ∀ x ∉ Icc a b, g x = 0)
    (hParam' : ∀ x ∈ Icc a' b', χ (q' x : ℂ) = (x : ℂ) + g x)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (B : ℝ≥0) (hLipβ : LipschitzWith B β)
    (hβBound : ∀ s : ℝ, |β s| ≤ 1) (hβZero : β 0 = 1) (ρ : ℝ)
    (hβOut : ∀ s ∉ Icc (-ρ) ρ, β s=0)
    (hRectangle : Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc (-ρ) ρ) ⊆ χ.target)
    (hInW : χ.symm '' (Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc (-ρ) ρ)) ⊆ ((↑) : ℍ → ℂ) '' W)
    (hSmall : K+B*η < 1)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ (t : unitInterval) x, x ∉ OrbitSurface.projection Γ '' W → A.map t.val x=x) ∧
      (∀ x ∈ Icc a' b', A.coverLift (1,q x)=q' x) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z)=z := by
  obtain ⟨d,S,hd,hLip,hCompact,hS,hAxis,hOut⟩ :=
    exists_supported_axis_coordinate_displacement g hg K hLipg η hBound hgOut
      β hβ B hLipβ hβBound hβZero ρ hβOut
  obtain ⟨A,hOutside,hFormula,hKeep⟩ := exists_actual_cut_chart_displacement_with_inner_support
    Ω W hΩ hInj hInside χ hχSource hχ hχInv d hd (K+B*η) hSmall hLip S hCompact
      (hS.symm ▸ hRectangle) hOut (hS.symm ▸ hInW) fixed hFixed
  refine ⟨A,hOutside,?_,hKeep⟩
  intro x hx
  have hSource : (q' x : ℂ) ∈ χ.source := hχSource.symm ▸
    mem_image_of_mem ((↑) : ℍ → ℂ) (hQ' (mem_image_of_mem q' hx))
  rw [hFormula 1 (q x) (hQ (mem_image_of_mem q hx)),hParam x hx,hAxis,
    show ((1 : unitInterval) : ℝ)=1 from rfl,Real.smoothTransition.one,one_smul,
    ←hParam' x hx,χ.left_inv hSource,UpperHalfPlane.ofComplex_apply]


end WP.Spectral.RelativeGeodesic

end

section

/-! Small changes on an inner written time interval are supported
inside its genuine projection sheet while tracking a larger old arc. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open Metric Set
open scoped ContDiff MatrixGroups NNReal UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- A sufficiently small actual C1 change on a narrow time interval
extends with support in its prescribed inner open sheet. The
written cover lift is tracked on the entire larger closed arc. -/
theorem exists_actual_compact_cut_motion_of_C1_close_arc_with_inner_support
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W)
    (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) {a b a' b' : ℝ}
    (hAB : Icc a b ⊆ Icc a' b')
    (hSimple : InjOn q (Icc a' b'))
    (hReg : ∀ x ∈ Icc a' b', deriv (fun y => (q y : ℂ)) x ≠ 0)
    (hQ : q '' Icc a' b' ⊆ V) (hQW : q '' Icc a b ⊆ W)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    ∃ ε > (0 : ℝ), ∀ (q' : ℝ → ℍ), ContDiff ℝ ∞ (fun t => (q' t : ℂ)) →
      EqOn q' q (Icc a b)ᶜ →
      (∀ x ∈ Icc a' b', ‖(q' x : ℂ)-(q x : ℂ)‖ ≤ ε ∧
        ‖deriv (fun t => (q' t : ℂ)) x-deriv (fun t => (q t : ℂ)) x‖ ≤ ε) →
      ∃ A : CompactCutIsotopy Γ C,
        (∀ (t : unitInterval) x, x ∉ OrbitSurface.projection Γ '' W → A.map t.val x=x) ∧
        (∀ x ∈ Icc a' b', A.coverLift (1,q x)=q' x) ∧
        ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z)=z := by
  obtain ⟨Ω,χ,_,_,hΩ,hQΩ,hΩV,hSource,hχ,hχInv,hAxis,_⟩ :=
    exists_actual_original_zero_normal_section_chart q hq hSimple hReg V hV hQ
  let E := Complex.equivRealProdCLM
  let Wc := ((↑) : ℍ → ℂ) '' W
  let D := χ.target ∩ χ.symm ⁻¹' Wc
  have hWc : IsOpen Wc := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap W hW
  have hD : IsOpen D := χ.isOpen_inter_preimage_symm hWc
  let Z := E.symm '' (Icc a b ×ˢ ({0} : Set ℝ))
  have hZ : IsCompact Z := (isCompact_Icc.prod isCompact_singleton).image E.symm.continuous
  have hZD : Z ⊆ D := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have hy₀ : y=0 := hy
    subst y
    have hX : (q x : ℂ) ∈ χ.source := hSource.symm ▸
      mem_image_of_mem _ (hQΩ (mem_image_of_mem q (hAB hx)))
    have hY : χ (q x : ℂ) = E.symm (x,0) := hAxis x (hAB hx)
    rw [←hY]
    refine ⟨χ.map_source hX,?_⟩
    change χ.symm (χ (q x : ℂ)) ∈ Wc
    rw [χ.left_inv hX]
    exact mem_image_of_mem _ (hQW (mem_image_of_mem q hx))
  obtain ⟨Δ,hΔ,hTube⟩ := hZ.exists_thickening_subset_open hD hZD
  let ρ := Δ/2
  have hρ : 0<ρ := half_pos hΔ
  have hRect : E.symm '' (Icc a b ×ˢ Icc (-ρ) ρ) ⊆ D := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have hRef : E.symm (x,(0 : ℝ)) ∈ Z := mem_image_of_mem E.symm ⟨hx,mem_singleton 0⟩
    apply hTube (ball_subset_thickening hRef Δ ?_)
    have hDiff : E.symm (x,y)-E.symm (x,(0 : ℝ))=(y : ℂ)*Complex.I := by
      apply Complex.ext <;> simp [E]
    rw [mem_ball,dist_eq_norm,hDiff,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    exact (abs_le.mpr hy).trans_lt (half_lt_self hΔ)
  have hRectIn : E.symm '' (Icc a b ×ˢ Icc (-ρ) ρ) ⊆ χ.target :=
    fun _ hx => (hRect hx).1
  have hRectW : χ.symm '' (E.symm '' (Icc a b ×ˢ Icc (-ρ) ρ)) ⊆ Wc := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hRect hx).2
  obtain ⟨β,B,hβ,hLipβ,hβBound,hβZero,hβOut⟩ := exists_smooth_lipschitz_axis_cutoff hρ
  let δ : ℝ≥0 := (2*(1+B))⁻¹
  have hδ : (0 : ℝ≥0)<δ := inv_pos.mpr (by positivity)
  have hSmall : δ+B*δ<1 := by
    apply NNReal.coe_lt_coe.mp
    push_cast
    change (2*(1+(B : ℝ)))⁻¹+B*(2*(1+(B : ℝ)))⁻¹<1
    have hP : 0<2*(1+(B : ℝ)) := by positivity
    rw [inv_eq_one_div]
    field_simp
    nlinarith [B.coe_nonneg]
  have hQχ : (fun x => (q x : ℂ)) '' Icc a' b' ⊆ χ.source := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hSource]
    exact mem_image_of_mem _ (hQΩ (mem_image_of_mem q hx))
  obtain ⟨ε,hε,hChart⟩ := exists_small_chart_error_of_C1_close χ
    (fun x => (q x : ℂ)) hq χ.source χ.open_source hχ hQχ (NNReal.coe_pos.mpr hδ)
  refine ⟨ε,hε,?_⟩
  intro q' hq' hEq hNear
  have hEqsmall : EqOn (fun x => (q' x : ℂ)) (fun x => (q x : ℂ)) (Icc a b)ᶜ :=
    fun x hx => congrArg ((↑) : ℍ → ℂ) (hEq hx)
  have hEqwide : EqOn (fun x => (q' x : ℂ)) (fun x => (q x : ℂ)) (Icc a' b')ᶜ :=
    hEqsmall.mono (compl_subset_compl.mpr hAB)
  obtain ⟨hQ',hg,hG⟩ := hChart (fun x => (q' x : ℂ)) hq' hEqwide hNear
  let g (x : ℝ) := χ (q' x : ℂ)-χ (q x : ℂ)
  have hQ'Ω : q' '' Icc a' b' ⊆ Ω := by
    rintro _ ⟨x,hx,rfl⟩
    have h := hQ' (mem_image_of_mem (fun x => (q' x : ℂ)) hx)
    rw [hSource] at h
    obtain ⟨z,hz,he⟩ := h
    exact (UpperHalfPlane.ext he) ▸ hz
  have hShape (x : ℝ) (hx : x∈Icc a' b') : χ (q' x : ℂ)=(x : ℂ)+g x := by
    dsimp only [g]
    rw [hAxis x hx,add_sub_cancel]
  exact exists_actual_cut_small_axis_perturbation_with_inner_support Ω W hΩ (hInj.mono hΩV)
    ((image_mono hΩV).trans hInside) χ hSource hχ hχInv q q' hQΩ hQ'Ω hAxis
    g hg δ (lipschitzWith_of_nnnorm_deriv_le (hg.differentiable (by simp))
      (fun x => NNReal.coe_le_coe.mp (hG x).2))
    δ (fun x => (hG x).1) (fun x hx => sub_eq_zero.mpr (congrArg χ (hEqsmall hx)))
    hShape β hβ B hLipβ hβBound hβZero ρ hβOut hRectIn hRectW hSmall fixed hFixed


end WP.Spectral.RelativeGeodesic

end

section

/-! Finite composition of the actual local small motions keeps
support inside the same narrow geometric sheet. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Metric Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- A regular arc family with unaltered exterior times inside the
larger chart requires motion only in the inner original sheet. -/
theorem exists_actual_cut_motion_of_regular_arc_family_with_inner_support
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    {a b a' b' : ℝ} (hAB : Icc a b ⊆ Icc a' b') (q : unitInterval → ℝ → ℍ)
    (hq : ∀ s, ContDiff ℝ ∞ (fun x => (q s x : ℂ)))
    (hSimple : ∀ s, InjOn (q s) (Icc a' b'))
    (hReg : ∀ s, ∀ x ∈ Icc a' b', deriv (fun y => (q s y : ℂ)) x ≠ 0)
    (hQ : ∀ s, q s '' Icc a' b' ⊆ V)
    (hQW : ∀ s, q s '' Icc a b ⊆ W)
    (hSame : ∀ s, EqOn (q s) (q 0) (Icc a b)ᶜ)
    (hValue : Continuous (fun p : unitInterval × Icc a' b' => (q p.1 p.2 : ℂ)))
    (hDeriv : Continuous (fun p : unitInterval × Icc a' b' => deriv (fun x => (q p.1 x : ℂ)) p.2))
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ (t : unitInterval) x, x ∉ OrbitSurface.projection Γ '' W → A.map t.val x = x) ∧
      (∀ x ∈ Icc a' b', A.coverLift (1, q 0 x) = q 1 x) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  classical
  let Rel (s t : unitInterval) :=
    ∃ A : CompactCutIsotopy Γ C,
      (∀ (u : unitInterval) x, x ∉ OrbitSurface.projection Γ '' W → A.map u.val x = x) ∧
      ∀ x ∈ Icc a' b', A.coverLift (1, q s x) = q t x
  have hId (s : unitInterval) : Rel s s := by
    let I : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
    exact ⟨I, fun _ _ _ => rfl, fun x _ =>
      I.coverLift_eq_self_of_projected_fixed (q s x) (fun _ => rfl) 1⟩
  have hTrans {s t v : unitInterval} (ht : Rel s t) (hv : Rel t v) : Rel s v := by
    obtain ⟨A, hA, hEndA⟩ := ht
    obtain ⟨B, hB, hEndB⟩ := hv
    refine ⟨A.followedBy B, ?_, ?_⟩
    · intro u x hx
      change B.map u.val (A.map u.val x) = x
      rw [hA u x hx, hB u x hx]
    · intro x hx
      rw [A.coverLift_followedBy, hEndA x hx, hEndB x hx]
  have hSymm {s t : unitInterval} (h : Rel s t) : Rel t s := by
    obtain ⟨A, hA, hEnd⟩ := h
    refine ⟨A.reversedAtEndpoint, ?_, ?_⟩
    · intro u x hx
      have hI : (A.map 1).symm x=x := (Homeomorph.symm_apply_eq _).mpr (hA 1 x hx).symm
      change A.map (1-u.val) ((A.map 1).symm x)=x
      rw [hI]
      exact hA (unitInterval.symm u) x hx
    · intro x hx
      rw [← hEnd x hx, A.coverLift_reversedAtEndpoint, unitInterval.symm_one, A.coverLift_zero]
  have hNear (s : unitInterval) : ∃ δ > (0 : ℝ), ball s δ ⊆ {t | Rel s t} := by
    obtain ⟨ε, hε, hMove⟩ := exists_actual_compact_cut_motion_of_C1_close_arc_with_inner_support
      V W hV hW hInj hInside (q s) (hq s) hAB (hSimple s) (hReg s) (hQ s) (hQW s) fixed hFixed
    obtain ⟨δv, hδv, hUV⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hValue) ε hε
    obtain ⟨δd, hδd, hUD⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hDeriv) ε hε
    refine ⟨min δv δd, lt_min hδv hδd, fun t ht => ?_⟩
    have hNear' : ∀ x ∈ Icc a' b', ‖(q t x : ℂ) - (q s x : ℂ)‖ ≤ ε ∧
        ‖deriv (fun y => (q t y : ℂ)) x - deriv (fun y => (q s y : ℂ)) x‖ ≤ ε := by
      intro x hx
      let y : Icc a' b' := ⟨x, hx⟩
      have hPair : dist (t, y) (s, y) = dist t s := by
        simp [Prod.dist_eq]
      have hv' : dist (t, y) (s, y) < δv := hPair.trans_lt
        ((mem_ball.mp ht).trans_le (min_le_left _ _))
      have hd' : dist (t, y) (s, y) < δd := hPair.trans_lt
        ((mem_ball.mp ht).trans_le (min_le_right _ _))
      have hv := hUV hv'
      have hd := hUD hd'
      exact ⟨by simpa only [dist_eq_norm] using hv.le, by simpa only [dist_eq_norm] using hd.le⟩
    have hRel : EqOn (q t) (q s) (Icc a b)ᶜ := fun x hx => (hSame t hx).trans (hSame s hx).symm
    obtain ⟨A, hA, hEnd, _⟩ := hMove (q t) (hq t) hRel hNear'
    exact ⟨A, hA, hEnd⟩
  let Reachable : Set unitInterval := {s | Rel 0 s}
  have hOpen : IsOpen Reachable := Metric.isOpen_iff.mpr fun s hs => by
    obtain ⟨δ, hδ, hRel⟩ := hNear s
    exact ⟨δ, hδ, fun t ht => hTrans hs (hRel ht)⟩
  have hOpenCompl : IsOpen Reachableᶜ := Metric.isOpen_iff.mpr fun s hs => by
    obtain ⟨δ, hδ, hRel⟩ := hNear s
    exact ⟨δ, hδ, fun t ht h => hs (hTrans h (hSymm (hRel ht)))⟩
  have hClosed : IsClosed Reachable := by simpa only [compl_compl] using hOpenCompl.isClosed_compl
  have hReach : Reachable = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨0, hId 0⟩
  have hOne : (1 : unitInterval) ∈ Reachable := hReach.symm ▸ mem_univ _
  obtain ⟨A, hA, hEnd⟩ := hOne
  refine ⟨A, hA, hEnd, fun t z hz => A.coverLift_eq_self_of_projected_fixed z (fun u => ?_) t⟩
  exact hA u _ (disjoint_left.mp hFixed (mem_image_of_mem _ hz))


end WP.Spectral.RelativeGeodesic

end
