import Papers.WP.Proof.Geometry.HyperbolicCoincidentAxis

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial

theorem cayley_axis_im_zero (t : ℝ) : (cayley (axis t)).im = 0 := by
  obtain ⟨s, hs, he⟩ := exists_verticalParameter t
  have h := axisCurve_eq_cayley 1 s hs
  rw [one_smul, he] at h
  rw [← h, axisCurve_identity]
  simp

end WP.Geometry.HyperbolicBoundary

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification Axial.PrimitiveRoots PrimitiveAxisBridge
open WP.Geometry.HyperbolicBoundary

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A deck transformation translating the actual primitive axis is an
integer power of its actual primitive endpoint, using the proved least
geometric period and freeness at one actual point. -/
theorem deck_power_of_primitive_axis_shift (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hp : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ)
    (b : Γ) (r : ℝ)
    (hb : ∀ t, (b : SL(2, ℝ)) • hyperbolicAxis γ hγ t = hyperbolicAxis γ hγ (t + r)) :
    ∃ n : ℤ, b = γ ^ n := by
  let u := primitiveAxis Γ γ hγ hp
  have hperiod : Function.Periodic (OrbitSurface.projection Γ ∘ u.axis) r := by
    intro t
    change OrbitSurface.projection Γ (hyperbolicAxis γ hγ (t + r)) =
      OrbitSurface.projection Γ (hyperbolicAxis γ hγ t)
    rw [← hb t]
    exact OrbitSurface.projection_smul Γ b _
  obtain ⟨n, hn⟩ := (primitiveAxis_periodic_iff Γ u r).mp hperiod
  change r = n * translationLength (γ : SL(2, ℝ)) at hn
  refine ⟨n, ?_⟩
  apply IsCancelSMul.right_cancel _ _ (hyperbolicAxis γ hγ 0)
  change (b : SL(2, ℝ)) • hyperbolicAxis γ hγ 0 =
    (γ : SL(2, ℝ)) ^ n • hyperbolicAxis γ hγ 0
  rw [hb, zpow_smul_axis _ _ _ (hyperbolicAxis_translates γ hγ), hn]

/-- Intersections of deck translates of the straight axis of an original
simple loop force the deck element to be a power of the original endpoint.
The proof includes both genuine crossing and the coincident-axis case. -/
theorem simple_axis_intersection_deck_power
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hγend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hp : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ)
    (b : Γ) (s t : ℝ)
    (he : hyperbolicAxis γ hγ s = (b : SL(2, ℝ)) • hyperbolicAxis γ hγ t) :
    ∃ n : ℤ, b = γ ^ n := by
  let P := conjugator γ hγ
  let Q : SL(2, ℝ) := P⁻¹ * b * P
  have he' : axis s = Q • axis t := by
    have h := congrArg (fun z : ℍ => P⁻¹ • z) he
    simpa only [hyperbolicAxis, conjugateAxis, P, Q, mul_smul, inv_smul_smul] using h
  obtain ⟨v, hv, hvaxis⟩ := exists_verticalParameter t
  have hz : (axisCurve Q v).im = 0 := by
    rw [axisCurve_eq_cayley Q v hv, hvaxis, ← he']
    exact cayley_axis_im_zero s
  rcases alternate_or_diameter_of_axisCurve_im_zero Q v hv hz with halt | hdiam
  · let G := wholeLift Γ F γ hγend
    obtain ⟨x, y, hxy⟩ := periodic_curves_cross γ γ hγ hγ G G
      (wholeLift_add_one Γ F γ hγend) (wholeLift_add_one Γ F γ hγend)
      (wholeLift_injective Γ f hsimple F hF γ hγend hγ) Q halt
    have hxy' : G x = (b : SL(2, ℝ)) • G y := by
      have h := congrArg (fun z : ℍ => P • z) hxy
      simpa only [normalizedCurve, P, Q, mul_smul, smul_inv_smul] using h
    exact wholeLift_intersection_deck_power Γ f hsimple F hF γ hγend b x y hxy'
  · have htr : 2 ≤ |Matrix.trace Q.val| := by
      have ht := trace_conjugate (b : SL(2, ℝ)) P⁻¹
      simp only [inv_inv] at ht
      rw [show Q = P⁻¹ * b * P from rfl, ht]
      exact abs_trace_ge_two Γ b
    obtain ⟨r, hr⟩ := exists_shift_of_diameter Q htr hdiam
    apply deck_power_of_primitive_axis_shift Γ γ hγ hp b r
    intro x
    change (b : SL(2, ℝ)) • (P • axis x) = P • axis (x + r)
    calc
      (b : SL(2, ℝ)) • (P • axis x) = P • (Q • axis x) := by
        simp only [Q, mul_smul, smul_inv_smul]
      _ = P • axis (x + r) := congrArg (fun z : ℍ => P • z) (hr x)

end WP.Geometry.HyperbolicModel.FreeLoops
