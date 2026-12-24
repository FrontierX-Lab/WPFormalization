import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinJointWeight

/-! Weigh the all-cusp event by an arbitrary measurable child profile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

open Physical.Surgery WP.V5.Local.BorderedWP
open ComplexEtale ComplexEtale.Forget

variable (hr : 2 < 2 * g + n)
local notation "S₁" => Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)
variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)).Words}
    {t : Fin n}

def outer (t : Fin n) (R : ℝ) (u : ℝ → ℝ≥0∞) :=
  ∫⁻ q in {q | pairMoment 0 t.succ q < R ^ 2 / 2},
    u (Real.sqrt (2 * pairMoment 0 t.succ q)) ∂(S₁).ν

theorem outer_read (t : Fin n) {R : ℝ}
    (hR : 0 < R) (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound)
    (u : ℝ → ℝ≥0∞) (hu : Measurable u) :
    outer hr t R u =
      ∫⁻ x, (Ioo 0 R).indicator u x * ShortExit.opened g n x ∂Leading.ray := by
  have hd : 0 < WP.V5.Local.Statements.pantsDimension g (n + 1) := by
    unfold WP.V5.Local.Statements.pantsDimension
    omega
  let B := ShortExit.allCusps hr
  let j := B.get.symm ⟨t.succ,Fin.succ_ne_zero _⟩
  have ht : (B.get j).val = t.succ := congrArg Subtype.val (B.get.apply_symm_apply _)
  obtain ⟨w,hw⟩ := choose_ends (S := S₁) hd 0 t.succ (Fin.succ_ne_zero _)
  have hk : Ends (S₁) 0 (B.get j).val w := ht.symm ▸ hw
  have hm : MeasurableSet {q : (S₁).Q | pairMoment 0 t.succ q < R ^ 2 / 2} :=
    measurableSet_lt (measurable_pairMoment _ _) measurable_const
  have hv := (hk.integral B j ((Ioo 0 R).indicator u) (hu.indicator measurableSet_Ioo)).2
  simp_rw [weighted_count hr hw hR hl hb,(S₁).section_exists.choose_spec.2 _] at hv
  rw [lintegral_indicator hm] at hv
  simp only [ShortExit.content_opened] at hv
  exact hv

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
