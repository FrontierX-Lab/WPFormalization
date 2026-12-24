import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorDistance
import Papers.WP.Proof.Spectral.Funnel.Energy.CompactFunnelCut
import Papers.WP.Proof.Spectral.Funnel.Energy.RadialCutoffProfile
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.LiftLinearity

/-! Radial localization of a genuine compact test preserves the original
smooth compact graph. Its entire cusp part is untouched. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CriticalTrials
open WP.Geometry.HyperbolicModel ConvexDomain Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- The radial cutoff of an arbitrary genuine compact source graph test
has a genuine compact graph pair on the same quotient. The function need
not solve an eigenvalue equation. -/
theorem actual_compact_graph_radial_cutoff
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huc : HasCompactSupport u) (a : ℝ) (ha : 0 < a)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hNear : ∀ r ≤ a, χ r = 1) :
    let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
    ∃ hw : ActualPDE.IsSmoothSquareIntegrable Γ w,
      HasCompactSupport w ∧
      (∃ T : ℝ, tsupport (u - w) ⊆ OrbitSurface.projection Γ ''
        ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Icc a T ×ˢ Icc (0 : ℝ) 1))) ∧
      ∃ d : ActualPDE.Surface Γ → ℂ, ∃ hd : MemLp d 2 (OrbitSurface.area Γ),
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ w z = d (OrbitSurface.projection Γ z)) ∧
        (hw.2.toLp w, hd.toLp d) ∈ ActualOperator.compactCorePairs Γ := by
  dsimp only
  let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let S := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  let p (y : S) := OrbitSurface.projection Γ (E.symm y.val)
  obtain ⟨N,_,hN⟩ := compact_outward_fermi_radial_bounded Γ C hconv hInv o ho γ hγ hAxis hSide
    (tsupport u) huc
  obtain ⟨K,_,hProf⟩ := exists_uniform_funnel_radial_cutoff
  obtain ⟨ρ,hρ,_,hρNear,hρFar,_,_,_,_⟩ := hProf N 1 zero_lt_one
  let ψ (r : ℝ) := (1 - χ r) * ρ r
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (contDiff_const.sub hχ).mul hρ
  have hZero (r : ℝ) (hr : r ∉ Icc a (N+1)) : ψ r = 0 := by
    by_cases h : r ≤ a
    · simp only [ψ, hNear r h, sub_self, zero_mul]
    · have h' : N+1 < r := lt_of_not_ge (fun hle => hr ⟨(lt_of_not_ge h).le,hle⟩)
      simp only [ψ, hρFar r h'.le, mul_zero]
  let v (x : ActualPDE.Surface Γ) :=
    (1 - actualFunnelRadialCutoff Γ γ hγ (fun r => 1 - ψ r) x) • u x
  obtain ⟨hv,_,_,_,_,hBand⟩ :=
    actual_compact_funnel_band_graph_pair_supported Γ u hu γ hγ a (N+1) ha ψ hψ hZero hinj
  have hwv : w = u - v := by
    funext x
    by_cases hx : x ∈ range p
    · obtain ⟨y,rfl⟩ := hx
      have hR : 0 < (E (E.symm y.val)).1 := by rw [E.apply_symm_apply]; exact y.property.1
      have hTχ := actualFunnelRadialCutoff_pullback Γ γ hγ χ hinj (E.symm y.val) hR
      have hTψ := actualFunnelRadialCutoff_pullback Γ γ hγ (fun r => 1-ψ r) hinj (E.symm y.val) hR
      change actualFunnelRadialCutoff Γ γ hγ χ (p y) = χ (E (E.symm y.val)).1 at hTχ
      change actualFunnelRadialCutoff Γ γ hγ (fun r => 1-ψ r) (p y) = 1-ψ (E (E.symm y.val)).1 at hTψ
      rw [E.apply_symm_apply] at hTχ hTψ
      dsimp only [w,v,Pi.sub_apply]
      rw [hTχ,hTψ]
      by_cases h : y.val.1 ≤ N
      · simp only [ψ,hρNear y.val.1 h,mul_one]
        rw [show 1 - (1 - (1 - χ y.val.1)) = 1 - χ y.val.1 by ring, sub_smul, one_smul]
        abel
      · have hz : u (p y) = 0 := by
          by_contra hU
          have hh := hN (E.symm y.val) (subset_tsupport u hU) hR
          change (E (E.symm y.val)).1 ≤ N at hh
          rw [E.apply_symm_apply] at hh
          exact h hh
        simp [hz]
    · have hOut (ξ : ℝ → ℝ) : actualFunnelRadialCutoff Γ γ hγ ξ x = 1 :=
        Function.extend_apply' (fun y : S => ξ y.val.1) (fun _ => 1) x hx
      simp only [w,v,Pi.sub_apply,hOut,one_smul,sub_self,zero_smul,sub_zero]
  have hw : ActualPDE.IsSmoothSquareIntegrable Γ w := by
    rw [hwv, sub_eq_add_neg, ← neg_one_smul ℂ v]
    exact smoothSquareIntegrable_add Γ _ _ hu (smoothSquareIntegrable_smul Γ (-1) _ hv)
  have hwc : HasCompactSupport w := huc.mono' (fun x hx => by
    apply subset_tsupport u
    intro h0
    exact hx (by simp [w,h0]))
  have hDiff : u - w = v := by rw [hwv]; abel
  exact ⟨hw,hwc,⟨N+1,hDiff.symm ▸ hBand⟩,actual_compact_smooth_graph_pair Γ w hw hwc⟩

end WP.V5.Spectral.FunnelModes
