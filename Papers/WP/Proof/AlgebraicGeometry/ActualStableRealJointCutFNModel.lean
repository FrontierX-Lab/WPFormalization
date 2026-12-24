import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutInnerDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSignedTwists
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNBound

/-! Normalize a genuine FN twist by its cuff length in the ordered model chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

def waistForm (d : ℕ) : Alt d 2 :=
  (standard d).compContinuousLinearMap (ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (ordered d ((interleave d).symm j)))

theorem waistForm_eval (u v : V) :
    waistForm d ![u, v] =
      ∑ i : Fin d, (u (ordered d (.inl i)) * v (ordered d (.inr i)) -
        v (ordered d (.inl i)) * u (ordered d (.inr i))) := by
  let K : V →L[ℝ] V := ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (ordered d ((interleave d).symm j))
  have h₁ (a : V) (k : Fin d) : K a (even k) = a (ordered d (.inl k)) := by
    change a (ordered d ((interleave d).symm (interleave d (.inl k)))) = _
    rw [Equiv.symm_apply_apply]
  have h₂ (a : V) (k : Fin d) : K a (odd k) = a (ordered d (.inr k)) := by
    change a (ordered d ((interleave d).symm (interleave d (.inr k)))) = _
    rw [Equiv.symm_apply_apply]
  change standard d (K ∘ ![u,v]) = _
  rw [show K ∘ ![u,v] = ![K u,K v] by funext j; fin_cases j <;> rfl, standard_eval]
  simp only [h₁, h₂, mul_comm]

def waistMoment (i : Fin d) (x : V) := x (ordered d (.inl i)) ^ 2 / 2
def waistAngle (i : Fin d) (x : V) := x (ordered d (.inr i)) / x (ordered d (.inl i))

def angleForm (f : V → ℝ) (x : V) : Alt d 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (fderiv ℝ f x)

theorem angle_apply (f : V → ℝ) (x v : V) : angleForm f x ![v] = fderiv ℝ f x v := rfl

theorem moment_deriv (i : Fin d) (x : V) :
    HasFDerivAt (waistMoment i)
      (x (ordered d (.inl i)) • (ContinuousLinearMap.proj (ordered d (.inl i)) :
        V →L[ℝ] ℝ)) x := by
  let l : V →L[ℝ] ℝ := ContinuousLinearMap.proj (ordered d (.inl i))
  have h : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (l x) (l x) := by
    convert ((hasDerivAt_id' (l x)).pow 2).div_const 2 using 1
    norm_num
  convert h.hasFDerivAt.comp x l.hasFDerivAt using 1
  · rfl
  refine ContinuousLinearMap.ext fun u => ?_
  simp [l, mul_comm]

theorem angle_turn (i : Fin d) {x : V} (h : 0 < x (ordered d (.inl i))) :
    DifferentiableAt ℝ (waistAngle i) x ∧
      angleForm (waistAngle i) x ![x (ordered d (.inl i)) • twist i] = 1 := by
  let t : V →L[ℝ] ℝ := ContinuousLinearMap.proj (ordered d (.inr i))
  let l : V →L[ℝ] ℝ := ContinuousLinearMap.proj (ordered d (.inl i))
  have hx : l x ≠ 0 := h.ne'
  have hg := t.hasFDerivAt.mul ((hasDerivAt_inv hx).hasFDerivAt.comp x l.hasFDerivAt)
  have hf : waistAngle i = ⇑t * ((fun y => y⁻¹) ∘ ⇑l) := by
    funext y
    exact div_eq_mul_inv _ _
  rw [hf]
  refine ⟨hg.differentiableAt, ?_⟩
  rw [angle_apply, hg.fderiv]
  have ht : t (twist i) = 1 := by simp [t, twist, frame_apply, Pi.basisFun_apply]
  have hl : l (twist i) = 0 := by simp [l, twist, frame_apply, Pi.basisFun_apply]
  rw [show x (ordered d (.inl i)) = l x from rfl]
  simp [ht, hl, hx]

theorem moment_contraction (i : Fin d) (x v : V) :
    waistForm d ![x (ordered d (.inl i)) • twist i, v] =
      -fderiv ℝ (waistMoment i) x v := by
  rw [waistForm_eval, (moment_deriv i x).fderiv]
  simp [twist, frame_apply, Pi.basisFun_apply, Pi.single_apply, mul_comm]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
