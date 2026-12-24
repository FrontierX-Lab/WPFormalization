import Papers.WP.Proof.Spectral.Funnel.Energy.SurfaceRadialCutoff
import Papers.WP.Proof.Spectral.Funnel.Energy.CompactSmoothGraph

/-! A compact radial band produces genuine smooth compact tests in the actual
Laplacian graph. The annulus is kept on the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A cutoff supported in a compact exterior radial band produces a pair
in the defining compact-core graph, without truncating either original cusp. -/
theorem actual_compact_funnel_band_graph_pair_supported
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (a b : ℝ) (ha : 0 < a)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hZero : ∀ r ∉ Icc a b, ψ r = 0)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let χ (r : ℝ) := 1 - ψ r
    let w (x : ActualPDE.Surface Γ) := (1 - actualFunnelRadialCutoff Γ γ hγ χ x) • u x
    ∃ hw : ActualPDE.IsSmoothSquareIntegrable Γ w,
      ∃ v : ActualPDE.Surface Γ → ℂ, ∃ hv : MemLp v 2 (OrbitSurface.area Γ),
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ w z = v (OrbitSurface.projection Γ z)) ∧
        (hw.2.toLp w, hv.toLp v) ∈ ActualOperator.compactCorePairs Γ ∧
        tsupport w ⊆ OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
          (Icc a b ×ˢ Icc (0 : ℝ) 1)) := by
  dsimp only
  let e := axialFermiChart (γ : SL(2, ℝ)) hγ
  let χ (r : ℝ) := 1 - ψ r
  let T := actualFunnelRadialCutoff Γ γ hγ χ
  let w (x : ActualPDE.Surface Γ) := (1 - T x) • u x
  let S := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  let K := OrbitSurface.projection Γ '' (e.symm '' (Icc a b ×ˢ Icc (0 : ℝ) 1))
  let p (x : S) := OrbitSurface.projection Γ (e.symm x.val)
  let f (x : S) := χ x.val.1
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).image e.symm.continuous).image
    (OrbitSurface.continuous_projection Γ)
  have hSupp : Function.support w ⊆ K := by
    intro x hx
    by_cases h : x ∈ range p
    · obtain ⟨q, rfl⟩ := h
      have ht : T (p q) = χ q.val.1 := by
        have hh := actualFunnelRadialCutoff_pullback Γ γ hγ χ hinj (e.symm q.val)
          (by
            change 0 < (e (e.symm q.val)).1
            rw [e.apply_symm_apply]
            exact q.property.1)
        change T (p q) = χ (e (e.symm q.val)).1 at hh
        rwa [e.apply_symm_apply] at hh
      have hr : q.val.1 ∈ Icc a b := by
        by_contra hbad
        apply hx
        simp [w, ht, χ, hZero _ hbad]
      exact ⟨e.symm q.val, ⟨q.val, ⟨hr, q.property.2.1, q.property.2.2.le⟩, rfl⟩, rfl⟩
    · have ht : T x = 1 := Function.extend_apply' f (fun _ => 1) x h
      exact (hx (by simp [w, ht])).elim
  have hwC : HasCompactSupport w :=
    hK.of_isClosed_subset (isClosed_tsupport w) (closure_minimal hSupp hK.isClosed)
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ w)
      UpperHalfPlane.upperHalfPlaneSet := by
    intro x hx
    let z : ℍ := ⟨x,hx⟩
    have huAt : ContDiffAt ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) x :=
      (hu.1 _ hx).contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hx)
    by_cases h : OrbitSurface.projection Γ z ∈ K
    · obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := h
      obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Γ z (e.symm y)).mp he.symm
      have hy' : 0 < (e (δ • z)).1 := by
        change (δ : SL(2, ℝ)) • z = e.symm y at hδ
        change 0 < (e ((δ : SL(2, ℝ)) • z)).1
        rw [hδ, e.apply_symm_apply]
        exact ha.trans_le hy.1.1
      let A := conjugator γ hγ
      let M := A⁻¹ * (δ : SL(2, ℝ))
      let g := Matrix.SpecialLinearGroup.mapGL ℝ M
      let r (q : ℂ) := Real.arsinh ((moebiusComplex g q).re / (moebiusComplex g q).im)
      have hg : 0 < g.val.det := by simp [g]
      have hRad (q : ℍ) : r (q : ℂ) = (e (δ • q)).1 := by
        have hm : moebiusComplex g (q : ℂ) = ((g • q : ℍ) : ℂ) := by simp [moebiusComplex]
        dsimp only [r]
        rw [hm]
        change Real.arsinh ((M • q).re / (M • q).im) = _
        change Real.arsinh ((M • q).re / (M • q).im) =
          Real.arsinh ((A⁻¹ • ((δ : SL(2, ℝ)) • q)).re /
            (A⁻¹ • ((δ : SL(2, ℝ)) • q)).im)
        simp only [M, mul_smul]
      have hMoebius : ContDiffAt ℝ (⊤ : ℕ∞) (moebiusComplex g) x :=
        (UpperHalfPlane.analyticAt_smul hg z).contDiffAt.restrict_scalars ℝ
      have hIm : (moebiusComplex g x).im ≠ 0 := by
        have hm : moebiusComplex g (z : ℂ) = ((g • z : ℍ) : ℂ) := by simp [moebiusComplex]
        change (moebiusComplex g (z : ℂ)).im ≠ 0
        rw [hm]
        exact (g • z).im_pos.ne'
      have hrC : ContDiffAt ℝ (⊤ : ℕ∞) r x := Real.contDiff_arsinh.contDiffAt.comp x
        ((Complex.reCLM.contDiff.contDiffAt.comp x hMoebius).div
          (Complex.imCLM.contDiff.contDiffAt.comp x hMoebius) hIm)
      have hrPos : 0 < r x := (hRad z) ▸ hy'
      have hRsm : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun q => ψ (r q) • ActualPDE.zeroExtendedLift Γ u q) x :=
        (hψ.contDiffAt.comp x hrC).smul huAt
      have hEvent : (fun q => ψ (r q) • ActualPDE.zeroExtendedLift Γ u q) =ᶠ[𝓝 x]
          ActualPDE.zeroExtendedLift Γ w := by
        filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hx,
          hrC.continuousAt (lt_mem_nhds hrPos)] with q hq hqr
        let y' : ℍ := ⟨q,hq⟩
        have hh := actualFunnelRadialCutoff_pullback Γ γ hγ χ hinj (δ • y')
          (by rw [← hRad]; exact hqr)
        rw [OrbitSurface.projection_smul Γ δ y', ← hRad] at hh
        change ψ (r (y' : ℂ)) • ActualPDE.zeroExtendedLift Γ u (y' : ℂ) =
          ActualPDE.zeroExtendedLift Γ w (y' : ℂ)
        simp only [ActualPDE.zeroExtendedLift, UpperHalfPlane.coe_im, y'.im_pos, ↓reduceDIte,
          UpperHalfPlane.mk_coe]
        change _ = (1 - T (OrbitSurface.projection Γ y')) • _
        change T (OrbitSurface.projection Γ y') = _ at hh
        rw [hh]
        simp [χ]
      exact (hRsm.congr_of_eventuallyEq hEvent.symm).contDiffWithinAt
    · have hPre : IsOpen (OrbitSurface.projection Γ ⁻¹' Kᶜ) :=
        hK.isClosed.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ)
      have hOpen : IsOpen (UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' Kᶜ)) :=
        UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hPre
      have hEq : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 x] ActualPDE.zeroExtendedLift Γ w := by
        have he : ∀ᶠ q in 𝓝 x, q ∈ UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' Kᶜ) :=
          hOpen.mem_nhds ⟨z,h,rfl⟩
        filter_upwards [he] with q hq
        obtain ⟨y, hy, rfl⟩ := hq
        simp only [ActualPDE.zeroExtendedLift, UpperHalfPlane.coe_im, y.im_pos, ↓reduceDIte,
          UpperHalfPlane.mk_coe]
        symm
        by_contra hz
        exact hy (hSupp hz)
      exact (contDiffAt_const.congr_of_eventuallyEq hEq.symm).contDiffWithinAt
  have hwC' : Continuous w := by
    apply (OrbitSurface.continuous_iff Γ w).mpr
    have h := hSmooth.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z : ℍ => z.im_pos)
    convert h using 1
    funext z
    simp [ActualPDE.zeroExtendedLift, z.im_pos]
  have hw : ActualPDE.IsSmoothSquareIntegrable Γ w := ⟨hSmooth, hwC'.memLp_of_hasCompactSupport hwC⟩
  obtain ⟨v, hv, hD, hGraph⟩ := actual_compact_smooth_graph_pair Γ w hw hwC
  exact ⟨hw, v, hv, hD, hGraph, closure_minimal hSupp hK.isClosed⟩

/-- A cutoff supported in a compact exterior radial band produces a pair
in the defining compact-core graph, without truncating either original cusp. -/
theorem actual_compact_funnel_band_graph_pair
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (a b : ℝ) (ha : 0 < a)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hZero : ∀ r ∉ Icc a b, ψ r = 0)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let χ (r : ℝ) := 1 - ψ r
    let w (x : ActualPDE.Surface Γ) := (1 - actualFunnelRadialCutoff Γ γ hγ χ x) • u x
    ∃ hw : ActualPDE.IsSmoothSquareIntegrable Γ w,
      ∃ v : ActualPDE.Surface Γ → ℂ, ∃ hv : MemLp v 2 (OrbitSurface.area Γ),
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ w z = v (OrbitSurface.projection Γ z)) ∧
        (hw.2.toLp w, hv.toLp v) ∈ ActualOperator.compactCorePairs Γ := by
  obtain ⟨hw, v, hv, hD, hGraph, _⟩ := actual_compact_funnel_band_graph_pair_supported Γ
    u hu γ hγ a b ha ψ hψ hZero hinj
  exact ⟨hw, v, hv, hD, hGraph⟩

end WP.V5.Spectral.FunnelModes
