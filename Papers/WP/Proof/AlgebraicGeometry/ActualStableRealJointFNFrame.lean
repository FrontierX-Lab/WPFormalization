import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNInterleave

/-! The standard matrix in the interleaved real frame, and orientation-independent determinants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)
open Matrix
variable {d : ℕ}
local notation "I" => Fin d ⊕ Fin d

def frame (e : I ≃ Fin (2 * d)) : Module.Basis I ℝ (RealModel d) :=
  (Pi.basisFun ℝ (Fin (2 * d))).reindex e.symm

theorem frame_apply (e : I ≃ Fin (2 * d)) (i : I) :
    frame e i = Pi.basisFun ℝ (Fin (2 * d)) (e i) :=
  Module.Basis.reindex_apply _ _ _

theorem gram_standard (d : ℕ) :
    gram (frame (interleave d)) (standard d) = darbouxMatrix (Fin d) := by
  have e₁ (i j : Fin d) : even i = even j ↔ i = j :=
    (interleave d).injective.eq_iff.trans Sum.inl.inj_iff
  have e₂ (i j : Fin d) : odd i = odd j ↔ i = j :=
    (interleave d).injective.eq_iff.trans Sum.inr.inj_iff
  have e₃ (i j : Fin d) : even i ≠ odd j := by
    exact fun h => Sum.inl_ne_inr ((interleave d).injective h)
  have e₄ (i j : Fin d) : odd i ≠ even j := (e₃ j i).symm
  ext i j
  rw [gram_apply,standard_eval,frame_apply,frame_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [interleave,Pi.basisFun_apply,Pi.single_apply,e₁,e₂,e₃,e₄,darbouxMatrix,
      Matrix.one_apply,eq_comm]

theorem det_frame (e f : I ≃ Fin (2 * d)) : |(frame f).det (frame e)| = 1 := by
  let b := Pi.basisFun ℝ (Fin (2 * d))
  have hf : ⇑(frame e) ∘ f.symm = ⇑b ∘ (f.symm.trans e) :=
    funext fun j => frame_apply _ _
  change |(b.reindex f.symm).det (frame e)| = _
  rw [Module.Basis.det_reindex,hf,AlternatingMap.map_perm,Module.Basis.det_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (f.symm.trans e)) with h | h <;>
    simp [h]

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
