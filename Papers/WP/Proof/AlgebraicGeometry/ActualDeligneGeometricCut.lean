import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRegularCut
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAuxiliarySymbol

/-! The actual split finite zero scheme yields a cut of the graded
logarithmic section ring, with no abstract evaluation maps supplied. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] [IsAlgClosed K] {g n k d e : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

abbrev opens (i : Fin (A).size) : (X).Opens := ((A).opens i).val

abbrev units (i j : Fin (A).size) : Γ(X, opens F i ⊓ opens F j) :=
  actualOpenFrameTransition (opens F) (A).frame i j

abbrev Sections (e : ℕ) := actualZariskiLinePowerSections (opens F) (units F) e

omit [IsAlgClosed K] in
theorem unit (i j : Fin (A).size) : IsUnit (units F i j) :=
  (actualOpenFrameTransition (opens F) (A).frame i j).isUnit

variable {Y : Scheme.{0}} [Finite ↥Y] (f : Y ⟶ F.prestable.curve)
    [LocallyOfFiniteType (f ≫ F.prestable.projection)]
    (t : Sections F e) (h : Equation (opens F) (units F) f t)
    (r : Fin k ≃ ↥Y)

def cut (h : Equation (opens F) (units F) f t) (r : Fin k ≃ ↥Y) :
    Symbol.Cut F e k where
  eqn := actualAffineSectionRing_gradeInclusion q (opens F) (units F) e t
  grade := ⟨t, rfl⟩
  eval j := atPoint q (opens F) (units F) f (A).covers (r j)
  vanishes j := vanishes q (opens F) (units F) f (A).covers (unit F) t (h.vanishes _ _ f t) (r j)

theorem regular : IsLeftRegular (cut F f t h r).eqn :=
  h.regular (opens F) (units F) f t

theorem recover [IsReduced Y] (z : ringOf F) (hz : z ∈ actualStablePowerPiece F (e + d))
    (he : (cut F f t h r).restrict z = 0) :
    ∃ w ∈ actualStablePowerPiece F d, (cut F f t h r).eqn * w = z := by
  obtain ⟨s, rfl⟩ := hz
  have ht : ∀ y, atPoint q (opens F) (units F) f (A).covers y
      (actualAffineSectionRing_gradeInclusion q (opens F) (units F) (e + d) s) = 0 := by
    intro y
    obtain ⟨j, rfl⟩ := r.surjective y
    exact congrFun he j
  have h₀ := detects q (opens F) (units F) f (A).covers (unit F) s ht
  obtain ⟨a, ha⟩ := h.divide (opens F) (units F) f t (d := d) s h₀
  refine ⟨actualAffineSectionRing_gradeInclusion q (opens F) (units F) d a, ⟨a, rfl⟩, ?_⟩
  exact (actualZariskiLineSectionRing_of_mul_of (opens F) (units F) t a).trans
    (congrArg (DirectSum.of (Sections F) (e + d)) ha)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
