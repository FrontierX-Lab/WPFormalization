import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReplacementArcWords
import Papers.WP.Proof.Geometry.HyperbolicLoops

/-! Read the shared replacement arc factors from the true lifts in the
original hyperbolic covering. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ

/-- The true deck readout as an ordinary-group homomorphism. The inverse
comes from Mathlib's multiplication convention on based paths. -/
def replacementDeckReadout (y : ℍ) : FundamentalGroup (OrbitSurface Γ) (π y) ≃* Γ :=
  (Loops.fundamentalGroupEquiv Γ y).trans (MulEquiv.inv' Γ).symm

/-- Project a replacement arc from a common initial lift to a prescribed
translate of the common terminal lift. -/
def projectReplacementArc {x y : ℍ} (d : Γ) (A : Path x (d • y)) :
    Path (π x) (π y) :=
  (A.map (OrbitSurface.continuous_projection Γ)).cast rfl (OrbitSurface.projection_smul Γ d y).symm

/-- The actual relative deck difference is the based replacement factor.
Both arcs have actual lifts with the same source, and their endpoints
differ by the displayed actual deck transformations. -/
theorem replacement_arc_deck_readout {x y : ℍ} (d e : Γ)
    (A : Path x (d • y)) (B : Path x (e • y)) :
    replacementDeckReadout Γ y
      (replacementArcClass (projectReplacementArc Γ d A) (projectReplacementArc Γ e B)) =
      d⁻¹ * e := by
  let T : ℍ → ℍ := fun w => e⁻¹ • w
  have hT : Continuous T := (OrbitSurface.isometry_action Γ e⁻¹).continuous
  let B₀ : Path y (T x) := (B.symm.map hT).cast (inv_smul_smul e y).symm rfl
  let A₀ : Path (T x) ((e⁻¹*d) • y) := (A.map hT).cast rfl (mul_smul _ _ _)
  let F := B₀.trans A₀
  let p := projectReplacementArc Γ d A
  let q := projectReplacementArc Γ e B
  have hB (t : I) : π (B₀ t) = q.symm t := by
    change π (e⁻¹ • B.symm t) = π (B.symm t)
    exact OrbitSurface.projection_smul Γ e⁻¹ _
  have hA (t : I) : π (A₀ t) = p t := by
    change π (e⁻¹ • A t) = π (A t)
    exact OrbitSurface.projection_smul Γ e⁻¹ _
  have hProj : Loops.projectedLoop Γ (e⁻¹ * d) F = q.symm.trans p := by
    ext t
    change π ((B₀.trans A₀) t) = (q.symm.trans p) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact hB _
    · exact hA _
  have hClass : replacementArcClass p q = Loops.projectedLoopClass Γ (e⁻¹*d) F := by
    unfold replacementArcClass Loops.projectedLoopClass
    rw [← Path.Homotopic.Quotient.mk_symm,← Path.Homotopic.Quotient.mk_trans,hProj]
    rfl
  change replacementDeckReadout Γ y (replacementArcClass p q) = _
  rw [hClass]
  change (MulEquiv.inv' Γ).symm (Loops.fundamentalGroupEquiv Γ y
    (Loops.projectedLoopClass Γ (e⁻¹*d) F)) = _
  rw [Loops.fundamentalGroupEquiv_projectedLoop]
  change (e⁻¹ * d)⁻¹ = d⁻¹ * e
  simp

#print axioms replacement_arc_deck_readout

end WP.V5.BoundaryRelabelProposal
