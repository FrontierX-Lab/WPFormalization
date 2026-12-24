import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialObjects
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral
open Set

/-- The paper's exact N_*(X*p)=sup_[0,a]|p|. -/
def huangPolynomialNorm (b : HuangBump) (p : Polynomial ℝ) : ℝ :=
  sSup ((fun x : ℝ => |p.eval x|) '' Icc 0 (huangMultiplierA b))

lemma huangPolynomialBound_norm (b : HuangBump) (p : Polynomial ℝ)
    (ha : 0 ≤ huangMultiplierA b) : HuangPolynomialBound b p (huangPolynomialNorm b p) := by
  have hb : BddAbove ((fun x : ℝ => |p.eval x|) '' Icc 0 (huangMultiplierA b)) :=
    (isCompact_Icc.image p.continuous.abs).bddAbove
  have hzero : |p.eval 0| ≤ huangPolynomialNorm b p :=
    le_csSup hb ⟨0, ⟨le_rfl, ha⟩, rfl⟩
  refine ⟨(abs_nonneg _).trans hzero, ?_⟩
  intro x hx
  exact le_csSup hb ⟨x, hx, rfl⟩

lemma huangPolynomialNorm_le (b : HuangBump) (p : Polynomial ℝ) (Z : ℝ)
    (ha : 0 ≤ huangMultiplierA b) (h : HuangPolynomialBound b p Z) :
    huangPolynomialNorm b p ≤ Z := by
  apply csSup_le
  · exact ⟨|p.eval 0|, ⟨0, ⟨le_rfl,ha⟩,rfl⟩⟩
  · rintro y ⟨x,hx,rfl⟩
    exact h.2 x hx

end WP.V5.Spectral
