import Papers.WP.Proof.Spectral.Hecke.Poincare.PoincareSeriesComparison
import Papers.WP.Proof.Spectral.Funnel.PingPong.FinitelyGeneratedParabolicGroup

/-! The SAME actual constructed PSL surface group, not an arbitrary
exponent-valued function substituted for the missing geometry. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral.FunnelPingPongProof
open scoped UpperHalfPlane MatrixGroups

/-- Actual group Poincare convergence on the fixed upper half-plane metric. -/
def surfacePoincareConverges (Gamma : SurfaceGroup) (z : ℝ) : Prop :=
  Summable (fun γ : Gamma.val.group=>Real.exp (-z*dist UpperHalfPlane.I ((γ:PSL2) • UpperHalfPlane.I)))

/-- Actual nonnegative convergence abscissa; no classical existence choice. -/
def surfaceCriticalExponent (Gamma : SurfaceGroup) : ℝ :=
  sInf {z : ℝ | 0 ≤ z ∧ surfacePoincareConverges Gamma z}

def sourceActionHom (w : ℝ) : FreeGroup Bool→*Equiv.Perm ℍ :=
  (MulAction.toPermHom (SL(2,ℝ)) ℍ).comp (sourceHom w)

lemma sourceActionHom_injective (w : ℝ) (hw : 2 < w) : Function.Injective (sourceActionHom w) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  by_contra hn
  apply sourceHom_moves_I w hw x hn
  exact congrArg (fun f:Equiv.Perm ℍ=>f UpperHalfPlane.I) hx

lemma sourceActionHom_range (w : ℝ) : (sourceActionHom w).range=twoParabolicGroup w := by
  unfold sourceActionHom
  rw [MonoidHom.range_comp,sourceHom_range]
  rfl

def sourceActionEquiv (w : ℝ) (hw : 2 < w) : FreeGroup Bool ≃* twoParabolicGroup w :=
  (MonoidHom.ofInjective (sourceActionHom_injective w hw)).trans
    (MulEquiv.subgroupCongr (sourceActionHom_range w))

/-- Actual isomorphic holonomy counts, with the SAME action on the SAME I. -/
theorem surface_poincare_converges_iff (w z : ℝ) (hw : 2 < w) :
    surfacePoincareConverges (parabolicSurfaceGroup w hw) z ↔ twoParabolicConverges w z := by
  let e1 : FreeGroup Bool ≃* (parabolicSurfaceGroup w hw).val.group :=
    MonoidHom.ofInjective (sourcePSLHom_injective w hw)
  let e2:=sourceActionEquiv w hw
  have h1:=e1.toEquiv.summable_iff (f:=fun γ : (parabolicSurfaceGroup w hw).val.group=>
    Real.exp (-z*dist UpperHalfPlane.I ((γ:PSL2) • UpperHalfPlane.I)))
  have h2:=e2.toEquiv.summable_iff (f:=fun γ : twoParabolicGroup w=>
    Real.exp (-z*dist UpperHalfPlane.I ((γ:Equiv.Perm ℍ) UpperHalfPlane.I)))
  simp only [Function.comp_def] at h1
  simp only [Function.comp_def] at h2
  exact h1.symm.trans h2

/-- The actual constructed closed PSL source group's exponent equals the
registered Hecke exponent. This supplies no unproved F_s model recognition. -/
theorem actual_surface_exponent_eq_hecke (w : ℝ) (hw : 2 < w) :
    surfaceCriticalExponent (parabolicSurfaceGroup w hw)=heckeExponent w := by
  have hset : {z : ℝ | 0 ≤ z ∧ surfacePoincareConverges (parabolicSurfaceGroup w hw) z}=
      {z : ℝ | 0 ≤ z ∧ twoParabolicConverges w z} := by
    exact Set.ext fun z => and_congr_right fun _ => surface_poincare_converges_iff w z hw
  change sInf _=heckeExponent w
  exact (congrArg sInf hset).trans (actual_twoParabolic_exponent w hw)

theorem actual_waist_surface_exponent (s : ℝ) (hs : 0 < s) :
    surfaceCriticalExponent (sourceParabolicAtWaist s hs)=heckeExponent (2*Real.cosh (s/4)) :=
  actual_surface_exponent_eq_hecke _ (source_waist_parameter_gt_two s hs)

end WP.V5.Spectral.HeckePoincareProof
