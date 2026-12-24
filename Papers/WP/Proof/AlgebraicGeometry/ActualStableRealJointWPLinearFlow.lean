import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPModelLift

/-! An explicit horizontal motion with prescribed vertical and angular velocity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {p : ℂ} {q : ℂ → ℂ} {J : E →L[ℝ] E} {φ : E × ℂ → ℝ}
    {v : E} {A : ℝ × ℂ → SL₂}
local notation "D₀" => (ver E 1, ver E Complex.I)

def drift (L : E × ℂ → ℂ) (x : E) (q : ℂ → ℂ) (a : ℝ × ℂ) : ℂ :=
  q a.2 + a.1 • L (x, q a.2)

def phaseDrift (K : E × ℂ → ℂ) (x : E) (q : ℂ → ℂ) (a : ℝ × ℂ) : ℝ :=
  a.1 * (K (x, q a.2)).im

variable {L : E × ℂ → ℂ}

theorem drift_smooth (h : SmoothAt L (x, q p)) (hq : SmoothAt q p) :
    SmoothAt (drift L x q) (0, p) := by
  have hg : SmoothAt (fun a : ℝ × ℂ => q a.2) (0, p) := hq.comp _ contDiffAt_snd
  have he : SmoothAt (fun a : ℝ × ℂ => L (x, q a.2)) (0, p) :=
    h.comp (f := fun a => (x, q a.2)) (0, p) (contDiffAt_const.prodMk hg)
  exact hg.add (contDiffAt_fst.smul he)

theorem framePhase_smooth (h : SmoothAt L (x, q p)) (hq : SmoothAt q p) :
    ContDiffAt ℝ ∞ (phaseDrift L x q) (0, p) := by
  have hg : SmoothAt (fun a : ℝ × ℂ => q a.2) (0, p) := hq.comp _ contDiffAt_snd
  have he : SmoothAt (fun a : ℝ × ℂ => L (x, q a.2)) (0, p) :=
    h.comp (f := fun a => (x, q a.2)) (0, p) (contDiffAt_const.prodMk hg)
  exact contDiffAt_fst.mul (Complex.imCLM.contDiff.contDiffAt.comp _
    he)

theorem drift_velocity (h : SmoothAt L (x, q p)) (hq : SmoothAt q p) :
    temporal (drift L x q) p = L (x, q p) := by
  apply (time_derivative ((drift_smooth h hq).differentiableAt (by simp))).unique
  have H := (((hasDerivAt_id' (0 : ℝ)).smul_const (L (x, q p))).const_add (q p))
  rw [one_smul] at H
  exact H

theorem phase_velocity (h : SmoothAt L (x, q p)) (hq : SmoothAt q p) :
    temporal (phaseDrift L x q) p = (L (x, q p)).im := by
  apply (time_derivative ((framePhase_smooth h hq).differentiableAt (by simp))).unique
  have H := ((hasDerivAt_id' (0 : ℝ)).mul_const (L (x, q p)).im)
  rw [one_mul] at H
  exact H

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
