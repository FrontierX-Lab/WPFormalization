import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualSmoothAmbientLift

/-! The actual global ambient lift restricted to a moving contour is the
original coherent annulus lift, with the identical base path and frame. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
  {n : ℕ} {f : Fin n → ClosedLoop (Space Γ C)} {motion : ℕ → CompactCutIsotopy Γ C}

/-- Covering uniqueness identifies the ambient and annular lifts at each
point of the original parameter square, including both seams. -/
theorem StraighteningAnnulus.actual_ambient_lift_eq_original_annulus
    (A : StraighteningAnnulus f motion) (k : ℕ) (i : Fin n)
    (L : C(ℝ × (ℝ × ℝ),ℍ))
    (hProj : ∀ t (z : ℍ), OrbitSurface.projection Γ (L (t,(z.re,Real.log z.im))) =
      (motion k).map t (OrbitSurface.projection Γ z))
    (hZero : ∀ z : ℍ, L (0,(z.re,Real.log z.im)) = z)
    (t s : unitInterval) :
    let z := A.frame i • (A.trace i).initialPoint s.val
    L (t.val,(z.re,Real.log z.im)) = A.lift k i (t,s) := by
  let π := OrbitSurface.projection Γ
  let z : ℍ := A.frame i • (A.trace i).initialPoint s.val
  let F (u : unitInterval) := L (u.val,(z.re,Real.log z.im))
  let H (u : unitInterval) := A.lift k i (u,s)
  have hZ : π z = ((f i).map s).val := by
    have h := A.projected k i 0 s
    rw [A.start] at h
    change π z = (motion k).map 0 ((f i).map s).val at h
    simpa only [(motion k).start,Homeomorph.refl_apply,id_eq] using h
  have hP : π ∘ F = π ∘ H := by
    funext u
    change π (L (u.val,(z.re,Real.log z.im))) = π (A.lift k i (u,s))
    exact (hProj u.val z).trans ((congrArg ((motion k).map u.val) hZ).trans (A.projected k i u s).symm)
  have hStart : F 0 = H 0 := by
    change L (0,(z.re,Real.log z.im)) = A.lift k i (0,s)
    rw [hZero,A.start]
  exact congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    (L.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    ((A.lift k i).continuous.comp (continuous_id.prodMk continuous_const))
    hP (0 : unitInterval) hStart) t

end WP.Spectral.RelativeGeodesic
