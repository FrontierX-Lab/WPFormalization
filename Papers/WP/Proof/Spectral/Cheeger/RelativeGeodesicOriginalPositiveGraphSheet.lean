import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalContourGraphSheet
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAmbientJacobian

/-! The local graph coordinates may be chosen with positive Jacobian. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Filter Function Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

private def originalHorizontalReflection : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The actual original graph chart can be read in positively oriented
linear coordinates, reflecting its horizontal parameter if necessary. -/
theorem original_periodic_contour_positive_log_height_graph_sheet
    (f : ClosedLoop (Space Γ C)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ)))
    (hProject : ∀ s : unitInterval, OrbitSurface.projection Γ (q s.val) = (f.map s).val)
    (hPeriodic : Function.Periodic (OrbitSurface.projection Γ ∘ q) 1)
    (t : ℝ) (hRegular : deriv (fun s => (q s : ℂ)) t ≠ 0)
    (O : Set (OrbitSurface Γ)) (hO : IsOpen O) (htO : OrbitSurface.projection Γ (q t) ∈ O) :
    ∃ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (g inv : ℝ → ℝ) (U : Set ℍ),
      let θ (s : ℝ) := (e (originalLogHeightChart (q s))).1
      let v (s : ℝ) := (e (originalLogHeightChart (q s))).2
      0 < e.toContinuousLinearMap.det ∧ IsOpen U ∧ q t ∈ U ∧
      InjOn (OrbitSurface.projection Γ) U ∧
      OrbitSurface.projection Γ '' U ⊆ O ∧
      ContDiff ℝ ∞ g ∧
      ContinuousAt inv (θ t) ∧ inv (θ t) = t ∧
      (∀ᶠ s in 𝓝 t, v s = g (θ s)) ∧
      (∀ᶠ u in 𝓝 (θ t), θ (inv u) = u ∧ v (inv u) = g u) ∧
      ∀ z ∈ U, (OrbitSurface.projection Γ z ∈ Subtype.val '' f.trace ↔
        (e (originalLogHeightChart z)).2 = g (e (originalLogHeightChart z)).1) := by
  obtain ⟨e,g,inv,U,h⟩ := original_periodic_contour_log_height_graph_sheet
    f hf q hq hProject hPeriodic t hRegular O hO htO
  by_cases hp : 0 < e.toContinuousLinearMap.det
  · exact ⟨e,g,inv,U,hp,h⟩
  · obtain ⟨hU,htU,hInj,hUO,hg,hI,ht,hGraph,hRight,hTrace⟩ := h
    let r := originalHorizontalReflection
    let E := e.trans r
    let θ (s : ℝ) := (e (originalLogHeightChart (q s))).1
    let v (s : ℝ) := (e (originalLogHeightChart (q s))).2
    let G (u : ℝ) := g (-u)
    let J (u : ℝ) := inv (-u)
    have hr (z : ℝ × ℝ) : r z = (-z.1,z.2) := rfl
    have hrD : r.toContinuousLinearMap.det = -1 := by
      rw [original_realPair_det]
      change (r (1,0)).1 * (r (0,1)).2 - (r (0,1)).1 * (r (1,0)).2 = -1
      rw [hr,hr]
      norm_num
    have heNZ : e.toContinuousLinearMap.det ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
    have he : e.toContinuousLinearMap.det < 0 := lt_of_le_of_ne (le_of_not_gt hp) heNZ
    have hD : 0 < E.toContinuousLinearMap.det := by
      change 0 < LinearMap.det (r.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.toLinearMap)
      rw [LinearMap.det_comp]
      change 0 < r.toContinuousLinearMap.det * e.toContinuousLinearMap.det
      rw [hrD,neg_one_mul,neg_pos]
      exact he
    have hθ (s : ℝ) : (E (originalLogHeightChart (q s))).1 = -θ s := rfl
    have hv (s : ℝ) : (E (originalLogHeightChart (q s))).2 = v s := rfl
    have hJ : ContinuousAt J (-θ t) := by
      have h : ContinuousAt inv (-(-θ t)) := by simpa only [neg_neg] using hI
      exact h.comp continuous_neg.continuousAt
    refine ⟨E,G,J,U,hD,hU,htU,hInj,hUO,hg.comp contDiff_neg,?_,?_,?_,?_,?_⟩
    · change ContinuousAt J (-θ t)
      exact hJ
    · change inv (-(-θ t)) = t
      rwa [neg_neg]
    · change ∀ᶠ s in 𝓝 t, v s = g (-(-θ s))
      simpa only [neg_neg] using hGraph
    · change ∀ᶠ u in 𝓝 (-θ t), -θ (inv (-u)) = u ∧ v (inv (-u)) = g (-u)
      have hCarry : Tendsto (fun u : ℝ => -u) (𝓝 (-θ t)) (𝓝 (θ t)) := by
        have h : Tendsto (fun u : ℝ => -u) (𝓝 (-θ t)) (𝓝 (-(-θ t))) :=
          continuous_neg.continuousAt
        simpa only [neg_neg] using h
      filter_upwards [hCarry.eventually hRight] with u hu
      have hE : θ (inv (-u)) = -u := hu.1
      exact ⟨by rw [hE,neg_neg],hu.2⟩
    · intro z hz
      change (OrbitSurface.projection Γ z ∈ Subtype.val '' f.trace ↔
        (e (originalLogHeightChart z)).2 = g (-(-(e (originalLogHeightChart z)).1)))
      rw [neg_neg]
      exact hTrace z hz

end WP.Spectral.RelativeGeodesic
