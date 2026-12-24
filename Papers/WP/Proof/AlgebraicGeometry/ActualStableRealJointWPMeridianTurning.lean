import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianTriple

/-! Winding numbers of complex readings on the circle, invariant under free homotopies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped unitInterval

def turn (f : Circle → ℂ) (hf : Continuous f) (hn : ∀ z, f z ≠ 0) : ℤ :=
  winding (normalizedLoop (phaseMap ⟨f,hf⟩ hn))

variable {f g : Circle → ℂ} {hf : Continuous f} {hg : Continuous g}
  {hn : ∀ z, f z ≠ 0} {hm : ∀ z, g z ≠ 0}

theorem turn_homotopy (F : I × Circle → ℂ) (hc : Continuous F) (hp : ∀ z, F z ≠ 0)
    (h0 : ∀ z, F (0, z) = f z) (h1 : ∀ z, F (1, z) = g z) :
    turn f hf hn = turn g hg hm := by
  let T := phaseMap (⟨F,hc⟩ : C(I × Circle,ℂ)) hp
  have hT (s : I) (z : Circle) : T (s,z) = phase (F (s,z)) (hp _) := rfl
  apply winding_homotopic
  refine ⟨{
    toFun := fun p : I × I => T (p.1, turnLoop 1 p.2) / T (p.1,1)
    continuous_toFun := T.continuous.comp
      (continuous_fst.prodMk ((turnLoop 1).continuous.comp continuous_snd)) |>.div'
      (T.continuous.comp (continuous_fst.prodMk continuous_const))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    change T _ / T _ = phase (f _) (hn _) / phase (f _) (hn _)
    simp only [hT, h0]
  · intro t
    change T _ / T _ = phase (g _) (hm _) / phase (g _) (hm _)
    simp only [hT, h1]
  · intro s t ht
    rcases ht with ht | ht
    · subst t
      change T (s,turnLoop 1 0) / T (s,1) = _
      rw [Path.source,div_self']
      exact (normalizedLoop (phaseMap ⟨f,hf⟩ hn)).source.symm
    · have he : t = 1 := ht
      subst t
      change T (s,turnLoop 1 1) / T (s,1) = _
      rw [Path.target,div_self']
      exact (normalizedLoop (phaseMap ⟨f,hf⟩ hn)).target.symm

theorem turn_mul (hf : Continuous f) (hn : ∀ z, f z ≠ 0)
    (hg : Continuous g) (hm : ∀ z, g z ≠ 0) :
    turn (fun z => f z * g z) (hf.mul hg) (fun z => mul_ne_zero (hn z) (hm z)) =
      turn f hf hn + turn g hg hm := by
  unfold turn
  rw [← winding_normalizedLoop_mul]
  apply congrArg (fun h : C(Circle,Circle) => winding (normalizedLoop h))
  exact ContinuousMap.ext fun x => phase_mul _ _ (hn x) (hm x)

theorem turn_id : turn (fun z : Circle => (z:ℂ)) continuous_subtype_val
    (fun z => z.coe_ne_zero) = 1 := by
  unfold turn
  rw [← winding_normalizedLoop_id]
  apply congrArg (fun h : C(Circle,Circle) => winding (normalizedLoop h))
  exact ContinuousMap.ext fun x => phase_of_circle x

theorem turn_conj : turn (fun z : Circle => conj (z:ℂ))
    (Complex.continuous_conj.comp continuous_subtype_val) (fun z => by simp) = -1 := by
  unfold turn
  rw [← winding_normalizedLoop_id, ← winding_normalizedLoop_inv]
  apply congrArg (fun h : C(Circle,Circle) => winding (normalizedLoop h))
  refine ContinuousMap.ext fun x => Circle.ext ?_
  change (phase (conj (x : ℂ)) (by simp) : ℂ) = (x⁻¹ : Circle)
  rw [phase_coe, Circle.coe_inv_eq_conj, Complex.norm_conj, Circle.norm_coe]
  simp

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
