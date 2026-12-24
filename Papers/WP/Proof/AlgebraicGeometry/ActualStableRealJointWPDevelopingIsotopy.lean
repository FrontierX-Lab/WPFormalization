import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingNormalized

/-! Interpolate the normalizing affine factors along an explicit complex path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local.FN
open scoped unitInterval

private def factor (a : ℂ) (t : I) : ℂ := Complex.exp ((t.val : ℂ) * Complex.log a)

private def adjusted (g : ℂ ≃ₜ ℂ) (x y a : ℂ) (t : I) : ℂ ≃ₜ ℂ :=
  ((Homeomorph.subRight ((t.val : ℂ) * x)).trans (shrink g t)).trans
    ((Homeomorph.mulLeft₀ (factor a t) (Complex.exp_ne_zero _)).trans
      (Homeomorph.addRight ((t.val : ℂ) * y)))

theorem coordinate_isotopy (H : ℍ ≃ₜ ℂ) (f : ℂ ≃ₜ ℂ) (x : ℂ)
    (hf : DifferentiableAt ℂ f x) (hk : DifferentiableAt ℂ f.symm (f x)) :
    IsotopicToIdentity (H.trans (f.trans H.symm)) := by
  obtain ⟨a, ha, h₀, hd, hi⟩ := normalize_at f x hf hk
  let g := normalizeGerm f x a ha
  have hg : g 0 = 0 := h₀
  have hg' : g.symm 0 = 0 := g.injective (by rw [g.apply_symm_apply, hg])
  have ht : Continuous (fun z : I × ℂ => (z.1.val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous (fun z : I × ℂ => factor a z.1) :=
    Complex.continuous_exp.comp (ht.mul continuous_const)
  refine isotopy_of_coordinate H f (adjusted g x (f x) a) ?_ ?_ ?_ ?_
  · apply Homeomorph.ext
    intro z
    change factor a 0 * (shrink g 0 (z - ((0 : I).val : ℂ) * x)) +
      ((0 : I).val : ℂ) * f x = z
    simp [factor, shrink_origin]
  · apply Homeomorph.ext
    intro z
    change factor a 1 * (shrink g 1 (z - ((1 : I).val : ℂ) * x)) +
      ((1 : I).val : ℂ) * f x = f z
    simp only [factor, show (1 : I).val = 1 from rfl, Complex.ofReal_one, one_mul,
      Complex.exp_log ha, shrink_finish]
    change a * (a⁻¹ * (f (z - x + x) - f x)) + f x = f z
    rw [sub_add_cancel, mul_inv_cancel_left₀ ha, sub_add_cancel]
  · exact (hc.mul ((shrink_continuous g hg hd).comp (continuous_fst.prodMk
      (continuous_snd.sub (ht.mul continuous_const))))).add (ht.mul continuous_const)
  · change Continuous (fun z : I × ℂ =>
      (shrink g z.1).symm ((factor a z.1)⁻¹ * (z.2 - (z.1.val : ℂ) * f x)) +
        (z.1.val : ℂ) * x)
    simp only [shrink_symm]
    exact ((shrink_continuous g.symm hg' hi).comp (continuous_fst.prodMk
      ((hc.inv₀ (fun _ => Complex.exp_ne_zero _)).mul
        (continuous_snd.sub (ht.mul continuous_const))))).add (ht.mul continuous_const)

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
