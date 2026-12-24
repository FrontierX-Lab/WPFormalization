import Papers.WP.Proof.Geometry.HyperbolicLiftVariation
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Local.Joint.PrimitiveAxes
import Papers.WP.Proof.Local.UniformPrimitive.CanonicalBridge
import Papers.WP.Proof.Topology.Annulus.CircleHomeomorphDegree
import Papers.WP.Proof.Topology.PlanarJordanBridge

/-! The actual geometric marking reads the exact original deck word
from two traversals of the same curve. The parameters may differ by
any homeomorphism of the circle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Topology.PlanarJordanBridge (circleParam)
open WP.Topology.SimpleLoopPrimitive (circle_homeomorph_real_lift_degree)

private theorem deck_word_conjugate_of_matched_lifts
    (R : SurfaceGroup) (l : SL2Lift (Deck R))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : Deck R) (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R))
    (hE : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (e d : PSL2) • F z)
    (A B : C(unitInterval,ℍ))
    (hAEnd : A 1 = (a : PSL2) • A 0)
    (hBEnd : B 1 = (b : PSL2) • B 0)
    (hMatch : ∀ t, projection R (F (A t)) = projection R (B t)) :
    ∃ d : Deck R, e a = d * b * d⁻¹ := by
  let : IsCancelSMul (Deck R) ℍ :=
    WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree R.val.group R.property.2
  obtain ⟨d,hd⟩ := (projection_eq_iff R (B 0) (F (A 0))).mp (hMatch 0).symm
  have hEq : F ∘ A = (fun t => (d : PSL2) • B t) := by
    let p := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
    have hP : p ∘ F ∘ A = p ∘ (fun t => (d : PSL2) • B t) := by
      funext t
      apply (liftHomeomorph R l).injective
      change projection R (F (A t)) = projection R ((d : PSL2) • B t)
      exact (hMatch t).trans (projection_smul R d _).symm
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap l.group).eq_of_comp_eq
      (F.continuous.comp A.continuous) ((isometry_smul ℍ (d : PSL2)).continuous.comp B.continuous) hP 0 hd.symm
  have hStep (t : unitInterval) : F (A t) = (d : PSL2) • B t := congrFun hEq t
  have hC : e a * d = d * b := by
    apply IsCancelSMul.right_cancel _ _ (B 0)
    change ((e a : PSL2) * (d : PSL2)) • B 0 = ((d : PSL2) * (b : PSL2)) • B 0
    rw [mul_smul,mul_smul,←hStep 0,←hE,←hAEnd,hStep 1,hBEnd]
  refine ⟨d,?_⟩
  rw [←hC,mul_inv_cancel_right]

/-- Exact matching of normalized parametrizations gives oriented
conjugacy of the original actual words. -/
theorem original_reference_axis_word_conjugate_of_marked_traversal
    (R : SurfaceGroup) (l : SL2Lift (Deck R))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : PSLAxis R) (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R))
    (hE : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (e d : PSL2) • F z)
    (hMatch : ∀ t : unitInterval, projection R (F (a.axis ((t:ℝ)*a.period))) =
      projection R (b.axis ((t:ℝ)*b.period))) :
    ∃ d : Deck R, e a.deck = d * b.deck * d⁻¹ := by
  let A : C(unitInterval,ℍ) := ⟨fun t => a.axis ((t:ℝ)*a.period),
    a.isometry.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
  let B : C(unitInterval,ℍ) := ⟨fun t => b.axis ((t:ℝ)*b.period),
    b.isometry.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
  have ha : A 1 = (a.deck : PSL2) • A 0 := by
    change a.axis ((1:ℝ)*a.period) = (a.deck : PSL2) • a.axis ((0:ℝ)*a.period)
    rw [one_mul,zero_mul,a.translates,zero_add]
  have hb : B 1 = (b.deck : PSL2) • B 0 := by
    change b.axis ((1:ℝ)*b.period) = (b.deck : PSL2) • b.axis ((0:ℝ)*b.period)
    rw [one_mul,zero_mul,b.translates,zero_add]
  exact deck_word_conjugate_of_matched_lifts R l _ _ F e hE A B ha hb hMatch

/-- A marked circle reparametrization reads the genuine unoriented
monodromy of two periodic reference lifts, including nongeodesic lifts
pulled back from actual bordered markings. -/
theorem original_reference_curve_word_orbit_of_circle_reparametrization
    (R : SurfaceGroup) (l : SL2Lift (Deck R))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : Deck R) (p q : C(ℝ,ℍ))
    (hp : ∀ t, p (t+1) = (a : PSL2) • p t)
    (hq : ∀ t, q (t+1) = (b : PSL2) • q t)
    (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R))
    (hE : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (e d : PSL2) • F z)
    (C : Metric.sphere (0:ℂ) 1 ≃ₜ Metric.sphere (0:ℂ) 1)
    (hMatch : ∀ (t : unitInterval) (u : ℝ), C (circleParam (t:ℝ)) = circleParam u →
      projection R (F (p (t:ℝ))) = projection R (q u)) :
    pslConjugateOrInverse (e a) b := by
  let J := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  let J₀ : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ) := J.trans (C.trans J.symm)
  obtain ⟨u,hu,hDeg⟩ := circle_homeomorph_real_lift_degree J₀
  have hParam (t : unitInterval) : C (circleParam (t:ℝ)) = circleParam (u t) := by
    have h := congrArg J (hu t)
    change J ((u t : ℝ) : AddCircle (1:ℝ)) = J (J.symm (C (J ((t:ℝ) : AddCircle (1:ℝ))))) at h
    rw [J.apply_symm_apply] at h
    simpa only [J,circleParam,AddCircle.homeomorphCircle_apply] using h.symm
  let A : C(unitInterval,ℍ) := ⟨fun t => p (t:ℝ),p.continuous.comp continuous_subtype_val⟩
  let B : C(unitInterval,ℍ) := ⟨fun t => q (u t),q.continuous.comp u.continuous⟩
  have ha : A 1 = (a : PSL2) • A 0 := by
    change p 1 = (a : PSL2) • p 0
    simpa only [zero_add] using hp 0
  have hEq (t : unitInterval) : projection R (F (A t)) = projection R (B t) :=
    hMatch t (u t) (hParam t)
  rcases hDeg with hx | hx
  · have hb : B 1 = (b : PSL2) • B 0 := by
      change q (u 1) = (b : PSL2) • q (u 0)
      rw [hx,hq]
    obtain ⟨d,hd⟩ := deck_word_conjugate_of_matched_lifts R l _ _ F e hE A B ha hb hEq
    refine ⟨d⁻¹,Or.inl ?_⟩
    rw [hd]
    group
  · have hb : B 1 = ((b⁻¹ : Deck R) : PSL2) • B 0 := by
      change q (u 1) = (b : PSL2)⁻¹ • q (u 0)
      rw [hx]
      have he := hq (u 0-1)
      rw [sub_add_cancel] at he
      rw [he,inv_smul_smul]
    obtain ⟨d,hd⟩ := deck_word_conjugate_of_matched_lifts R l _ _ F e hE A B ha hb hEq
    refine ⟨d⁻¹,Or.inr ?_⟩
    rw [hd]
    group

/-- A genuine circle reparametrization has degree one or minus one, so
its actual marked trace determines exactly the unoriented deck orbit. -/
theorem original_reference_axis_word_orbit_of_circle_reparametrization
    (R : SurfaceGroup) (l : SL2Lift (Deck R))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : PSLAxis R) (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R))
    (hE : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (e d : PSL2) • F z)
    (C : Metric.sphere (0:ℂ) 1 ≃ₜ Metric.sphere (0:ℂ) 1)
    (hMatch : ∀ (t : unitInterval) (u : ℝ), C (circleParam (t:ℝ)) = circleParam u →
      projection R (F (a.axis ((t:ℝ)*a.period))) = projection R (b.axis (u*b.period))) :
    pslConjugateOrInverse (e a.deck) b.deck := by
  let p : C(ℝ,ℍ) := ⟨fun t => a.axis (t*a.period),
    a.isometry.continuous.comp (continuous_id.mul continuous_const)⟩
  let q : C(ℝ,ℍ) := ⟨fun t => b.axis (t*b.period),
    b.isometry.continuous.comp (continuous_id.mul continuous_const)⟩
  have hp (t : ℝ) : p (t+1) = (a.deck : PSL2) • p t := by
    change a.axis ((t+1)*a.period) = (a.deck : PSL2) • a.axis (t*a.period)
    rw [add_mul,one_mul,a.translates]
  have hq (t : ℝ) : q (t+1) = (b.deck : PSL2) • q t := by
    change b.axis ((t+1)*b.period) = (b.deck : PSL2) • b.axis (t*b.period)
    rw [add_mul,one_mul,b.translates]
  exact original_reference_curve_word_orbit_of_circle_reparametrization R l _ _ p q hp hq F e hE C hMatch

end WP.V5.Local.BorderedSource
