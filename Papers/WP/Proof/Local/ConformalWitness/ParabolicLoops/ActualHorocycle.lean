import Papers.WP.Proof.Local.ConformalWitness.ParabolicLoops.HorizontalRepresentative
import Papers.WP.Proof.Local.ConformalWitness.LoopSeparation.ActualLoops
import Papers.WP.Proof.Geometry.ActualClosedCuspTails

/-! SAME actual signed-period horocycle and closed-tail point graphs.
Original f is freely homotopic to these circles; no end bounded by f is assumed. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ParabolicLoops

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry

/-- The original endpoint circle, scaled to its actual signed parabolic shift. -/
def signedCircle (q : ℝ) (hq : q ≠ 0) : LoopCircle ≃ₜ AddCircle q :=
  WP.Critical.ShortConfiguration.loopCircleHomeomorphAddCircle.trans
    (AddCircle.homeomorphAddCircle 1 q one_ne_zero hq)

@[simp] theorem signedCircle_parameter (q : ℝ) (hq : q ≠ 0) (t : unitInterval) :
    signedCircle q hq (Quot.mk loopCircleEndpoint t) = ((t : ℝ) * q : ℝ) := by
  change AddCircle.homeomorphAddCircle 1 q one_ne_zero hq ((t : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.homeomorphAddCircle_apply_mk]
  simp

/-- Every original interval parameter, with exactly the same frame and shift. -/
theorem horizontalLoop_actualHorocycle_parameter (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (e : ℝ) (t : unitInterval) :
    (horizontalLoop Gamma gamma P q hact (Real.exp (cuspCutHeight q e))
      (Real.exp_pos _)).map t =
      actualHorocycle Gamma gamma P q hform e ((t : ℝ) * q : ℝ) := by
  let E := parabolicQuotientHomeomorph P gamma q hform
  let z := P • ParabolicDeformation.horizontal q (Real.exp (cuspCutHeight q e))
    (Real.exp_pos _) (t : ℝ)
  have hc : E (OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) z) =
      ((((t : ℝ) * q : ℝ) : AddCircle q), cuspCutHeight q e) := by
    rw [parabolicQuotientHomeomorph_projection]
    change ((((P⁻¹ • z).re : ℝ) : AddCircle q), Real.log (P⁻¹ • z).im) = _
    dsimp only [z]
    rw [inv_smul_smul]
    change ((((t : ℝ) * q : ℝ) : AddCircle q), Real.log (Real.exp (cuspCutHeight q e))) = _
    rw [Real.log_exp]
  change cuspInclusion Gamma gamma (OrbitSurface.projection _ z) =
    cuspInclusion Gamma gamma (E.symm _)
  rw [← hc, E.symm_apply_apply]

/-- WHOLE circle equality is established on the real quotient parameters. -/
theorem horizontalLoop_circleMap_actualHorocycle (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z)) (e : ℝ) :
    (horizontalLoop Gamma gamma P q hact (Real.exp (cuspCutHeight q e))
      (Real.exp_pos _)).circleMap =
      (actualHorocycle Gamma gamma P q hform e).comp ⟨signedCircle q hq,
        (signedCircle q hq).continuous⟩ := by
  apply ContinuousMap.ext
  intro z
  induction z using Quot.ind with
  | _ t =>
    change _ = actualHorocycle Gamma gamma P q hform e (signedCircle q hq (Quot.mk _ t))
    rw [signedCircle_parameter]
    exact horizontalLoop_actualHorocycle_parameter Gamma gamma P q hform hact e t

/-- Actual deep horocycle closed embedding gives the ORIGINAL Simple property. -/
theorem horizontalLoop_actual_simple (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (gamma : Gamma)
    (hgamma : gamma ∈ primitiveParabolics Gamma) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4) :
    IsClosedEmbedding (horizontalLoop Gamma gamma P q hact (Real.exp (cuspCutHeight q e))
      (Real.exp_pos _)).circleMap ∧
    (horizontalLoop Gamma gamma P q hact (Real.exp (cuspCutHeight q e))
      (Real.exp_pos _)).Simple := by
  have hc : IsClosedEmbedding (horizontalLoop Gamma gamma P q hact
      (Real.exp (cuspCutHeight q e)) (Real.exp_pos _)).circleMap := by
    rw [horizontalLoop_circleMap_actualHorocycle Gamma gamma P q hq hform hact e]
    exact (actualHorocycle_isClosedEmbedding Gamma gamma hgamma P q hform hq e he hequarter).comp
      (signedCircle q hq).isClosedEmbedding
  exact ⟨hc, WP.V5.Local.ConformalWitness.LoopSeparation.simple_of_circleMap_injective _ hc.injective⟩

/-- The same actual closed tail has EXACTLY this once-traversed circle as its
zero-section, with the signed original period. No abstract end replaces it. -/
theorem horizontalLoop_closedTail_parameter (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (e : ℝ) (z : LoopCircle) :
    (horizontalLoop Gamma gamma P q hact (Real.exp (cuspCutHeight q e))
      (Real.exp_pos _)).circleMap z =
      actualClosedTail Gamma gamma P q hform e
        (signedCircle q hq z, ⟨cuspCutHeight q e, by simp⟩) := by
  rw [horizontalLoop_circleMap_actualHorocycle Gamma gamma P q hq hform hact e]
  rfl


/-- One consumption of the ORIGINAL simple loop/lift constructs the SAME
primitive endpoint, signed frame, actual deep circles and closed tails, with
all point graphs and free homotopies. No desired cusp end bounded by f field. -/
theorem simple_parabolic_actual_representatives (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Gamma ∘ F = f.map)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) (hne : gamma ≠ 1)
    (hpar : |Matrix.trace (gamma : SL(2, ℝ)).val| = 2) :
    ∃ (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
      (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
      (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z)),
      gamma ∈ primitiveParabolics Gamma ∧ ∀ (e : ℝ), 0 < e → e < 1 / 4 →
        f.FreelyHomotopic (horizontalLoop Gamma gamma P q hact
          (Real.exp (cuspCutHeight q e)) (Real.exp_pos _)) ∧
        IsClosedEmbedding (horizontalLoop Gamma gamma P q hact
          (Real.exp (cuspCutHeight q e)) (Real.exp_pos _)).circleMap ∧
        (horizontalLoop Gamma gamma P q hact
          (Real.exp (cuspCutHeight q e)) (Real.exp_pos _)).Simple ∧
        IsClosedEmbedding (actualClosedTail Gamma gamma P q hform e) ∧
        ∀ z : LoopCircle,
          (horizontalLoop Gamma gamma P q hact (Real.exp (cuspCutHeight q e))
            (Real.exp_pos _)).circleMap z =
            actualClosedTail Gamma gamma P q hform e
              (signedCircle q hq z, ⟨cuspCutHeight q e, by simp⟩) := by
  obtain ⟨hprim, P, q, hq, hform, hact, hhom⟩ :=
    simple_parabolic_horizontal_representatives Gamma f hsimple F hF gamma hend hne hpar
  have hgamma : gamma ∈ primitiveParabolics Gamma := ⟨hne, hpar, hprim⟩
  refine ⟨P, q, hq, hform, hact, hgamma, fun e he hequarter => ?_⟩
  have hs := horizontalLoop_actual_simple Gamma gamma hgamma P q hq hform hact e he hequarter
  exact ⟨hhom _ (Real.exp_pos _), hs.1, hs.2,
    actualClosedTail_isClosedEmbedding Gamma gamma hgamma P q hform hq e he hequarter,
    fun z => horizontalLoop_closedTail_parameter Gamma gamma P q hq hform hact e z⟩

end WP.V5.Local.ConformalWitness.ParabolicLoops
