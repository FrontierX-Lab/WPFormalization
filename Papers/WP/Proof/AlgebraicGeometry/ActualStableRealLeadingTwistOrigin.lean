import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNeckWords

/-! Allow signed changes of twist origins depending measurably on the entire length vector. -/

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






open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}



open WP.External.HyperbolicPacking WP.V5.Local.BorderedSource WP.V5.Stage1.DisjointCarriers


open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open BasedPair

structure Offsets (S : Fixed) where
  origin : (Fin (pantsDimension S.g S.n) → ℝ) → (Fin (pantsDimension S.g S.n) → ℝ)
  measurable : Measurable origin
  sign : Fin (pantsDimension S.g S.n) → ℝ
  signed : ∀ i, sign i = 1 ∨ sign i = -1

namespace Offsets

variable (G : Offsets S)
local notation "X" => PositiveFNDomain S.g S.n

def apply (p : X) : X :=
  ⟨(p.val.1,fun i => G.origin p.val.1 i + G.sign i * p.val.2 i),p.property⟩

theorem measurable_apply : Measurable G.apply := by
  have h₁ := measurable_fst.comp (measurable_subtype_coe (p := fnPositiveCone S.g S.n))
  have h₂ := measurable_snd.comp (measurable_subtype_coe (p := fnPositiveCone S.g S.n))
  apply Measurable.subtype_mk
  exact h₁.prodMk (measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp (G.measurable.comp h₁)).add
      (measurable_const.mul ((measurable_pi_apply i).comp h₂)))

theorem commutes (p : X) (i : Fin (pantsDimension S.g S.n)) (t : ℝ) :
    G.apply (borderedFNTwistCoordinate i p t) =
      borderedFNTwistCoordinate i (G.apply p) (G.sign i * t) := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases h : j = i <;> simp [apply,borderedFNTwistCoordinate,h,mul_add,add_assoc]

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E} (A : Adapted S V w pr)

def changed : Adapted S V w pr where
  D := A.D
  base := A.base
  adapted := A.adapted
  slot := A.slot
  read := (cutFNPositiveCoordinates A.D A.slot) ∘ G.apply ∘
    (cutFNPositiveCoordinates A.D A.slot).symm ∘ A.read
  measurable := (cutFNPositiveCoordinates A.D A.slot).measurable.comp
    (G.measurable_apply.comp
      ((cutFNPositiveCoordinates A.D A.slot).symm.measurable.comp A.measurable))
  sign i := G.sign i * A.sign i
  oriented i := by
    rcases G.signed i with h|h <;> rcases A.oriented i with h'|h' <;> simp [h,h']
  lengths p := by
    simp only [comp_apply,MeasurableEquiv.symm_apply_apply]
    exact A.lengths p
  twists := by
    intro q p i t
    let J := cutFNPositiveCoordinates A.D A.slot
    have h : ∀ v, q v = G.apply ((J.symm ∘ A.read ∘ A.base.symm) v) := by
      intro v
      simp only [q,J,comp_apply,MeasurableEquiv.symm_apply_apply]
    rw [h,h,A.twists,G.commutes,mul_assoc]
  words y := by
    let J := cutFNPositiveCoordinates A.D A.slot
    have h (p : X) : (J (G.apply p)).1 = (J p).1 := rfl
    change V.read (J (G.apply (J.symm (A.read y)))).1 = _
    rw [h,J.apply_symm_apply,A.words]

end Offsets

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
