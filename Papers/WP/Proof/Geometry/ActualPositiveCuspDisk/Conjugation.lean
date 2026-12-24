import Papers.WP.Proof.Geometry.ActualCuspDisk.ActualChart

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.PositiveCuspDisk
open WP.V5.Spectral.CuspDisk Set

/-- Real conjugation on the ORIGINAL closed punctured unit disk. It is
not declared holomorphic and does not create a new filling or analytic atlas. -/
def conjugateDisk:WP.Topology.PlanarPolarCylinder.PuncturedDisk ≃ₜ
    WP.Topology.PlanarPolarCylinder.PuncturedDisk where
  toFun z:=⟨star z.val,by simpa only [norm_star,star_ne_zero] using z.property⟩
  invFun z:=⟨star z.val,by simpa only [norm_star,star_ne_zero] using z.property⟩
  left_inv z:=by apply Subtype.ext;exact star_star z.val
  right_inv z:=by apply Subtype.ext;exact star_star z.val
  continuous_toFun:=(Complex.continuous_conj.comp continuous_subtype_val).subtype_mk
    (fun z=>by
      change ‖star z.val‖≤1 ∧ star z.val≠0
      simpa only [norm_star,star_ne_zero] using z.property)
  continuous_invFun:=(Complex.continuous_conj.comp continuous_subtype_val).subtype_mk
    (fun z=>by
      change ‖star z.val‖≤1 ∧ star z.val≠0
      simpa only [norm_star,star_ne_zero] using z.property)

lemma conjugateDisk_norm (z:WP.Topology.PlanarPolarCylinder.PuncturedDisk):
    ‖(conjugateDisk z).val‖=‖z.val‖:=by
  change ‖star z.val‖=‖z.val‖
  exact norm_star _

/-- The fixed metric factor is radial, so real conjugation preserves the
entire factor, including its exact value at the filled center. -/
lemma diskFactor_conjugate (b:ℝ) (z:ℂ):diskFactor b (star z)=diskFactor b z:=by
  unfold diskFactor diskHeight
  simp only [star_eq_zero,norm_star]

/-- Positive physical angle, obtained by an EXPLICIT conjugation of the
frozen negative-angle chart. No holomorphic equivalence is inferred from
norm/radius or a bare topological circle homeomorphism. -/
lemma positive_polar_coordinate (theta:ℝ) (u:Ici (0:ℝ)):
    (conjugateDisk (cuspPolarDisk ((theta:AddCircle (1:ℝ)),u))).val=
      (Real.exp (-2*Real.pi*u.val):ℂ)*Complex.exp ((2*Real.pi*theta:ℝ)*Complex.I):=by
  change star (cuspPolarDisk ((theta:AddCircle (1:ℝ)),u)).val=_
  rw [cuspPolarDisk_physical_coordinate]
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,←Complex.exp_conj]
  rw [mul_comm]
  congr 1
  congr 1
  apply Complex.ext <;> simp

end WP.V5.Spectral.PositiveCuspDisk
