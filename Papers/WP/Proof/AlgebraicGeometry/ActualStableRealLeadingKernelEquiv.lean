import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTwistKernel

/-! The integral period map identifies the restriction kernel without multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements





variable {S : Fixed} {m r : ℕ} {Z : Fin m → Fixed} {H : Subgroup S.G}
    {x : PositiveLengths r} {p : twists Z r → S.X}

namespace Cutting

variable (C : Cutting (S := S) H Z x p)

def point (Z : Fin m → Fixed) : labels Z :=
  fun i => (Z i).F.chart.symm ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩

theorem period_injective (x : PositiveLengths r) : Injective (physicalTwistPeriodVector x) := by
  intro n m h
  ext i
  have hh : (n i : ℝ) * x.val i = (m i : ℝ) * x.val i := congrFun h i
  exact_mod_cast mul_right_cancel₀ (x.property i).ne' hh

theorem period_element (n : Fin r → ℤ) : ∃ u : C.restriction.ker,
    ∀ t y, p (physicalTwistPeriodVector x n + t,y) = u.val • p (t,y) := by
  obtain ⟨u,hu,he⟩ := C.period_mem n
  exact ⟨⟨u,hu⟩,he⟩

def translate (n : Fin r → ℤ) := (C.period_element n).choose

theorem translate_action (n : Fin r → ℤ) (t : Fin r → ℝ) (y : labels Z) :
    p (physicalTwistPeriodVector x n + t,y) = (C.translate n).val • p (t,y) :=
  (C.period_element n).choose_spec t y

theorem translate_injective : Injective C.translate := by
  intro n m h
  have he := C.translate_action n 0 (point Z)
  rw [h,← C.translate_action,add_zero,add_zero] at he
  exact period_injective x (congrArg Prod.fst (C.injective he))

theorem translate_surjective (hf : FreeOn (S := S) H) : Surjective C.translate := by
  intro u
  obtain ⟨n,hn⟩ := C.periodic u.val u.property
  refine ⟨n,Subtype.ext (hf (p (0,point Z)) ?_)⟩
  change (C.translate n).val • p (0,point Z) = u.val • p (0,point Z)
  rw [← C.translate_action,add_zero,hn]

def kernel (hf : FreeOn (S := S) H) : (Fin r → ℤ) ≃ C.restriction.ker :=
  Equiv.ofBijective C.translate ⟨C.translate_injective,C.translate_surjective hf⟩

theorem translate_add (hf : FreeOn (S := S) H) (n m : Fin r → ℤ) :
    C.translate (n + m) = C.translate n * C.translate m := by
  apply Subtype.ext
  apply hf (p (0,point Z))
  change (C.translate (n + m)).val • p (0,point Z) =
    ((C.translate n).val * (C.translate m).val) • p (0,point Z)
  rw [← C.translate_action,period_add,add_assoc,C.translate_action,C.translate_action,mul_smul]

end Cutting
end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
