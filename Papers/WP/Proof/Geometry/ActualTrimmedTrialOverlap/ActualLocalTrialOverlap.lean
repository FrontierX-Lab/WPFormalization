import Papers.WP.Proof.Geometry.ActualTrimmedTrialOverlap.ActualTrimmedInteriorRadial

/-! The original local inward trial equals the original quotient pullback
on its intersection with the literal trimmed interior. The strict physical
radius is proved geometrically, not supplied as an overlap/trace hypothesis. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_local_trial_eq_on_trimmed_interior (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ)
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (delta : Gamma)
    (b : ℝ) (hb : Classes.length Gamma c < b) (lo hi : ℝ) (v f : Plane → ℂ)
    (hside : let R := physicalTrimmingRadius (Classes.length Gamma c) b
      (lo = 0 ∧ hi = R + 1 ∧ ∀ p : Plane, R < p.1 → v p = f p) ∨
        (lo = -(R + 1) ∧ hi = 0 ∧ ∀ p : Plane, p.1 < -R → v p = f p))
    (p : Plane) (hp : p.1 ∈ Icc lo hi)
    (htrim : (actualCutLiftFermiChart Gamma c delta).symm p ∈
      interior (actualTrimmedPieceDomain Gamma F z b)) : v p = f p := by
  have hrad := actual_trimmed_interior_radial_gt Gamma F z c hc delta b hb p htrim
  rcases hside with ⟨rfl, rfl, hsame⟩ | ⟨rfl, rfl, hsame⟩
  · rw [abs_of_nonneg hp.1] at hrad
    exact hsame p hrad
  · rw [abs_of_nonpos hp.2] at hrad
    exact hsame p (by linarith)

end WP.V5.Stage1.FermiCollar
