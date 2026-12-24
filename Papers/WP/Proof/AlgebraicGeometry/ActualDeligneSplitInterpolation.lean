import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSectionInterpolation
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLinePowerClosedTestLifting

/-! Restriction of sections to a finite reduced subscheme. Multiplication
by a function on that scheme scales the actual rational evaluations. -/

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

omit [IsAlgClosed K] [Finite ↥Y] in
private theorem transfer {i : ι} (p : pt K ⟶ Y) (hi : ⊤ ≤ (p ≫ f) ⁻¹ᵁ W O i)
    {d : ℕ} (s z : Grade d) (c : Γ(Y, ⊤))
    (h : f.app (W O i) (z.val i) =
      openCoefficientRestriction le_top c * f.app (W O i) (s.val i)) :
    actualLinePowerRationalFrameEvaluation O u (p ≫ f) hi z =
      evaluation p c * actualLinePowerRationalFrameEvaluation O u (p ≫ f) hi s := by
  let χ := Scheme.ΓSpecIso (CommRingCat.of K)
  let L := p.appLE (f ⁻¹ᵁ W O i) ⊤ hi ≫ χ.hom
  have he : Y.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ W O i ≤ ⊤)).op ≫ L = evaluation p := by
    rw [show L = p.appLE (f ⁻¹ᵁ W O i) ⊤ hi ≫ χ.hom from rfl, ← Category.assoc,
      Scheme.Hom.map_appLE]
    rfl
  have hc : L (openCoefficientRestriction le_top c) = evaluation p c :=
    ConcreteCategory.congr_hom he c
  unfold actualLinePowerRationalFrameEvaluation
  change ((p ≫ f).appLE (W O i) ⊤ hi ≫ χ.hom) (z.val i) =
    evaluation p c * ((p ≫ f).appLE (W O i) ⊤ hi ≫ χ.hom) (s.val i)
  rw [Scheme.Hom.comp_appLE, Category.assoc]
  change L (f.app (W O i) (z.val i)) = evaluation p c * L (f.app (W O i) (s.val i))
  rw [h, map_mul, hc]

theorem scale {d : ℕ} (s : Grade d)
    (hp : Function.Surjective (actualFramedLinePower_pullbackOpen O u f d ⊤))
    [IsReduced Y] (v : Y → K) :
    ∃ z : Grade d, ∀ y, atPoint q O u f hO y (actualAffineSectionRing_gradeInclusion q O u d z) =
      v y * atPoint q O u f hO y (actualAffineSectionRing_gradeInclusion q O u d s) := by
  obtain ⟨c,hc⟩ := actualFiniteReducedScheme_section_exists_evaluation (f ≫ q) v
  let a := openCoefficientRestriction (le_top : f ⁻¹ᵁ (⊤ : X.Opens) ≤ ⊤) c
  obtain ⟨z,hz⟩ := hp (a • actualFramedLinePower_pullbackOpen O u f d ⊤ s)
  refine ⟨z, fun y => ?_⟩
  rw [atPoint, eval_of, eval_of, ← hc y]
  apply transfer O u f _ _ s z c
  let i := (frame_at q O f hO y).choose
  have he := congrArg (fun b => b.val i) hz
  change f.app (W O i) (z.val i) =
    openCoefficientRestriction (f.preimage_mono (inf_le_left : W O i ≤ ⊤))
      a * f.app (W O i) (s.val i) at he
  unfold a at he
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans] at he
  exact he

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
