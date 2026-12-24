import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLinePowerClosedTestLifting
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLinePowerRationalTestEvaluation

/-! Surjectivity at each chosen rational point of the actual zero scheme. -/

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

open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1

variable [IsAlgClosed K] [IsReduced X] {Y : Scheme.{0}} [Finite ↥Y]
    (f : Y ⟶ X) [LocallyOfFiniteType (f ≫ q)] (hO : iSup O = ⊤)
    (L : X.Modules)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    {g d e : ℕ} (P : PrestableFieldFibre q g)

abbrev jump (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
local notation "U" => jump O L F
local notation "G" => actualZariskiLinePowerSections O U

variable (t : actualZariskiLinePowerSections O (jump O L F) e)
    (h : Equation O (jump O L F) f t)
    (ha : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (jump O L F) t))
    (hc : ∀ Z (hZ : Z ∈ irreducibleComponents X),
      hZ.1.genericPoint ∈ actualZariskiLinePowerSections_nonvanishing O (jump O L F) t)
    (hv : Subsingleton (actualNativeAffineModuleCohomology q
      (actualZariskiGluedLine O (fun i j => jump O L F i j ^ d)) 1))

include P h ha hc hv in
theorem lift_one (y : Y) :
    ∃ s : G (d + e), atPoint q O U f hO y
      (actualAffineSectionRing_gradeInclusion q O U (d + e) s) = 1 := by
  let p := point q f y
  let _ := P.proper
  let _ : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id q p (point_ground q f y)
  have ht : actualFramedLinePower_pullbackOpen O U p e ⊤ t = 0 := by
    apply Subtype.ext
    funext i
    let a := finiteReducedScheme_rationalPoint (f ≫ q) y
    change a.app (f ⁻¹ᵁ W O i) (f.app (W O i) (t.val i)) = 0
    rw [h.vanishes O U f t, map_zero]
  have hp := actualNodalFramedLinePower_globalClosedTest_lift_of_nativeH1_zero
    q P L O F p hO t ha hc ht hv
  have hr : Function.Surjective (actualLinePowerRationalFrameEvaluation O U p
      (frame_at q O f hO y).choose_spec (d := d + e)) := by
    apply actualFramedLinePower_rationalFrameEvaluation_surjective O U p _ _ _ _ hp
    · intro j
      change openCoefficientRestriction (show O j ≤ O j ⊓ O j from le_inf le_rfl le_rfl)
        (U j j ^ (d + e)) = 1
      rw [jump, map_pow, actualOpenFrameTransition_diagonal O F, one_pow]
    · intro j k l
      simp only [jump, map_pow, ← mul_pow]
      rw [actualOpenFrameTransition_cocycle O F j k l inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]
  obtain ⟨s, hs⟩ := hr 1
  refine ⟨s, ?_⟩
  rw [atPoint, eval_of]
  exact hs

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
