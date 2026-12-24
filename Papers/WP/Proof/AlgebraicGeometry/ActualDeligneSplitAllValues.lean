import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitInterpolation

/-! Interpolation in the original section ring on all points at once. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    [IsAlgClosed K] {Y : Scheme.{0}} [Finite ↥Y] (f : Y ⟶ X)
    [LocallyOfFiniteType (f ≫ q)] (hO : iSup O = ⊤)
local notation "Grade" => actualZariskiLinePowerSections O u
local notation "A" => actualAffineSectionRing q O u

theorem all_values [IsReduced Y] {d : ℕ}
    (hp : Function.Surjective (actualFramedLinePower_pullbackOpen O u f d ⊤))
    (hs : ∀ y, ∃ s : Grade d,
      atPoint q O u f hO y (actualAffineSectionRing_gradeInclusion q O u d s) = 1)
    (v : Y → K) : ∃ a ∈ actualAffineSectionRing_grade q O u d,
      ∀ y, atPoint q O u f hO y a = v y := by
  classical
  let _ := Fintype.ofFinite ↥Y
  choose s he using hs
  let L := actualAffineSectionRing_gradeInclusion q O u d
  choose t ht using fun y => scale q O u f hO (s y) hp (fun z => if y = z then v y else 0)
  have hm (y : Y) : L (t y) ∈ actualAffineSectionRing_grade q O u d := ⟨_, rfl⟩
  refine ⟨∑ y, L (t y), Submodule.sum_mem _ (fun y _ => hm y), fun z => ?_⟩
  rw [map_sum]
  change ∑ y, atPoint q O u f hO z (actualAffineSectionRing_gradeInclusion q O u d (t y)) = _
  rw [Finset.sum_eq_single z]
  · simp [ht, he]
  · intro y _ h
    simp [ht, h]
  · simp

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
