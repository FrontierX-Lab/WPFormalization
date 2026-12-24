import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowers
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityNativeH1
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenStructureSheafH1Lifting
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleOrderedCechLift

/-! The actual projective-line line glued by the nonnegative Laurent powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.ProjectiveH1

variable (K : Type) [Field K]

private abbrev X := projectiveLine K
private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W := (lineOverlap K).opensRange

private abbrev res {U V : (X K).Opens} (h : V ≤ U) : Γ(X K, U) →+* Γ(X K, V) :=
  ((X K).presheaf.map (homOfLE h).op).hom

private theorem res_trans {U V A : (X K).Opens} (h : V ≤ U) (j : A ≤ V) (s : Γ(X K, U)) :
    res K j (res K h s) = res K (j.trans h) s := by
  change (X K).presheaf.map (homOfLE j).op ((X K).presheaf.map (homOfLE h).op s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem falseTrue_le : O K false ⊓ O K true ≤ W K := (lineOverlap_range K).ge
private theorem trueFalse_le : O K true ⊓ O K false ≤ W K := by
  rw [inf_comm]
  exact falseTrue_le K

private def t (d : ℕ) : Γ(X K, W K)ˣ := (linePositivePowerTransition_isUnit K d).unit

/-- The actual transition family on the two original affine projective charts. -/
def linePositivePowerTransitionFamily (d : ℕ) (i j : Bool) : Γ(X K, O K i ⊓ O K j) :=
  match i, j with
  | false, false => 1
  | true, true => 1
  | false, true => res K (falseTrue_le K) (↑(t K d)⁻¹)
  | true, false => res K (trueFalse_le K) (↑(t K d))

/-- The prescribed degree reads off the original Laurent coefficient in the two charts. -/
theorem linePositivePowerTransitionFamily_true_false (d : ℕ) :
    linePositivePowerTransitionFamily K d true false =
      res K (trueFalse_le K) (linePositivePowerTransition K d) :=
  congrArg (res K (trueFalse_le K)) (linePositivePowerTransition_isUnit K d).unit_spec

private theorem diag (d : ℕ) (i : Bool) :
    res K (show O K i ≤ O K i ⊓ O K i from le_inf le_rfl le_rfl)
      (linePositivePowerTransitionFamily K d i i) = 1 := by
  cases i <;> exact map_one _

private theorem cocycle (d : ℕ) (i j k : Bool) :
    let T := O K i ⊓ (O K j ⊓ O K k)
    res K (show T ≤ O K i ⊓ O K j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (linePositivePowerTransitionFamily K d i j) *
      res K (show T ≤ O K j ⊓ O K k from inf_le_right)
        (linePositivePowerTransitionFamily K d j k) =
      res K (show T ≤ O K i ⊓ O K k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (linePositivePowerTransitionFamily K d i k) := by
  cases i <;> cases j <;> cases k <;>
    simp only [linePositivePowerTransitionFamily, map_one, res_trans, one_mul, mul_one]
  all_goals rw [← map_mul]
  · rw [Units.inv_mul, map_one]
  · rw [Units.mul_inv, map_one]

/-- The genuine line with the prescribed Laurent-power transition. -/
def actualProjectiveLinePositivePower (d : ℕ) : (X K).Modules :=
  actualZariskiGluedLine (O K) (linePositivePowerTransitionFamily K d)

/-- The literal two affine charts are unit frames of the genuine positive-power line. -/
def actualProjectiveLinePositivePower_chartFrame (d : ℕ) (i : Bool) :
    (actualProjectiveLinePositivePower K d).over (O K i) ≅
      SheafOfModules.unit ((X K).ringCatSheaf.over (O K i)) :=
  actualZariskiGluedLine_overFrame (O K) (linePositivePowerTransitionFamily K d)
    (diag K d) (cocycle K d) i

/-- The original positive-power line is locally free on the original projective line. -/
theorem actualProjectiveLinePositivePower_locallyFree (d : ℕ) :
    (actualProjectiveLinePositivePower K d).IsLocallyFree :=
  actualZariskiGluedLine_locallyFree (O K) (linePositivePowerTransitionFamily K d)
    (diag K d) (cocycle K d) ((lineTwoChartCover K).iSup_opensRange)

private theorem hW (i : Bool) : W K ≤ O K i := by
  change (lineOverlap K).opensRange ≤ O K i
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private theorem res_refl {U : (X K).Opens} (a : Γ(X K, U)) :
    res K (le_refl U) a = a := by
  change (X K).presheaf.map ((𝟙 U).op) a = a
  simp

private abbrev M (d : ℕ) := actualProjectiveLinePositivePower K d
private abbrev chartFrame (d : ℕ) (i : Bool) :=
  actualOpenFrameSections (actualProjectiveLinePositivePower_chartFrame K d i) (le_refl _)
private abbrev overlapFrame (d : ℕ) (i : Bool) :=
  actualOpenFrameSections (actualProjectiveLinePositivePower_chartFrame K d i) (hW K i)
private abbrev lineRes (d : ℕ) (i : Bool) (a : Γ(M K d, O K i)) : Γ(M K d, W K) :=
  ((M K d).val.map (homOfLE (hW K i)).op).hom a

private theorem overlap_frame_transition (d : ℕ) (s : Γ(M K d, W K)) :
    overlapFrame K d true s = linePositivePowerTransition K d * overlapFrame K d false s := by
  have h := actualZariskiGluedLine_overFrame_transition
    (O K) (linePositivePowerTransitionFamily K d) (diag K d) (cocycle K d)
    (hW K true) (hW K false) s
  change overlapFrame K d true s =
    res K (le_inf (hW K true) (hW K false)) (linePositivePowerTransitionFamily K d true false) *
      overlapFrame K d false s at h
  rw [linePositivePowerTransitionFamily_true_false, res_trans, res_refl] at h
  exact h

private theorem frame_restriction (d : ℕ) (i : Bool) (value : Γ(X K, O K i)) :
    overlapFrame K d i (lineRes K d i ((chartFrame K d i).symm value)) =
      res K (hW K i) value := by
  have h := actualOpenFrameSections_restrict (actualProjectiveLinePositivePower_chartFrame K d i)
    (le_refl _) (hW K i) ((chartFrame K d i).symm value)
  change overlapFrame K d i (lineRes K d i ((chartFrame K d i).symm value)) =
    res K (hW K i) (chartFrame K d i ((chartFrame K d i).symm value)) at h
  rwa [LinearEquiv.apply_symm_apply] at h

/-- The actual positive-power line has a surjective two-open Čech difference
on the literal affine cover of the original projective line. -/
theorem actualProjectiveLinePositivePower_cech_difference (d : ℕ) (z : Γ(M K d, W K)) :
    ∃ a : Γ(M K d, O K false), ∃ b : Γ(M K d, O K true),
      lineRes K d true b - lineRes K d false a = z := by
  obtain ⟨s₀, s₁, h⟩ := linePositivePower_sectionDifference K d (overlapFrame K d true z)
  refine ⟨(chartFrame K d false).symm s₀, (chartFrame K d true).symm s₁,
    (overlapFrame K d true).injective ?_⟩
  rw [map_sub, frame_restriction, overlap_frame_transition, frame_restriction]
  exact h

private abbrev S (d : ℕ) : AdditiveSheaves (X K) :=
  (SheafOfModules.toSheaf (X K).ringCatSheaf).obj (M K d)

private def affineChartIso (d : ℕ) (i : Bool) :
    (openRestriction (linePolynomialChart K i)).obj (S K d) ≅
      structureAb (Spec (CommRingCat.of (Polynomial K))) := by
  let f := linePolynomialChart K i
  let e := f.isoOpensRange
  let a := actualZariskiGluedLine_restrictFrame (O K) (linePositivePowerTransitionFamily K d)
    (diag K d) (cocycle K d) i
  let j := (Scheme.Modules.restrictFunctorCongr f.isoOpensRange_hom_ι.symm).app (M K d)
  let k := (Scheme.Modules.restrictFunctorComp e.hom (O K i).ι).app (M K d)
  exact (SheafOfModules.toSheaf _).mapIso
    (j ≪≫ k ≪≫ (Scheme.Modules.restrictFunctor e.hom).mapIso a ≪≫
      Scheme.Modules.restrictUnitIso e.hom)

private theorem additive_split (d : ℕ) (U : (X K).Opens) (h : U = W K)
    (hi : U ≤ O K false) (hj : U ≤ O K true) (z : (S K d).obj.obj (op U)) :
    ∃ a : (S K d).obj.obj (op (O K false)), ∃ b : (S K d).obj.obj (op (O K true)),
      abRes (S K d) hj b - abRes (S K d) hi a = z := by
  subst U
  exact actualProjectiveLinePositivePower_cech_difference K d z

set_option maxHeartbeats 950000 in
-- Exactness is proved on the actual additive sheaf underlying the glued line.
/-- The native first sheaf cohomology of every nonnegative power line
on the original projective line vanishes. -/
theorem actualProjectiveLinePositivePower_native_H1_subsingleton (d : ℕ) :
    letI := structureHasExt (X K)
    Subsingleton ((S K d).H 1) := by
  let := structureHasExt (X K)
  let e : S K d ⟶ Injective.under (S K d) := Injective.ι (S K d)
  let p := cokernel.π e
  let T := ShortComplex.mk e p (cokernel.condition e)
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel e }
  have hSplit (z : (S K d).obj.obj (op (O K false ⊓ O K true))) :
      ∃ a : (S K d).obj.obj (op (O K false)), ∃ b : (S K d).obj.obj (op (O K true)),
        abRes (S K d) inf_le_right b - abRes (S K d) inf_le_left a = z :=
    additive_split K d _ (lineOverlap_range K).symm inf_le_left inf_le_right z
  apply subsingleton_H1_of_global_surjective T hT
  refine global_surjective_of_two_open_charts (O K) ((lineTwoChartCover K).iSup_opensRange)
    hSplit e p (cokernel.condition e) hT ?_
  intro b
  have hLift := affineChart_surjective_of_kernel_restrictionIso (linePolynomialChart K b)
    (affineChartIso K d b) e p (cokernel.condition e) hT
  have eqU : linePolynomialChart K b ''ᵁ ⊤ = O K b :=
    Scheme.Hom.image_top_eq_opensRange _
  rw [eqU] at hLift
  exact hLift

private theorem positiveExact_of_twoOpen_nativeH1 {K : Type} [CommRing K] {Y : Scheme.{0}}
    [HasExt.{0} (AdditiveSheaves Y)] (A : TopCat.Sheaf (ModuleCat.{0} K) Y)
    {m : ℕ} (U : Fin m → Y.Opens) (hU : iSup U = ⊤) (hm : m ≤ 2)
    (hZero : Subsingleton (((forgetCoefficients
      (J := Opens.grothendieckTopology Y)).obj A).H 1)) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex A U) := by
  let C := actualFiniteOrderedCechComplex A U
  intro j
  cases j with
  | zero => exact actualFiniteOrderedCech_exact_one_of_nativeH1_zero A U hU hZero
  | succ j =>
    let : Subsingleton (C.X (j + 2)) :=
      actualFiniteOrderedCechComplex_bounded A U (j + 2) (by omega)
    intro x
    have hx : x = 0 := Subsingleton.elim _ _
    constructor
    · intro _
      exact ⟨0, (map_zero (C.d (j + 1) (j + 2)).hom).trans hx.symm⟩
    · intro _
      rw [hx]
      exact map_zero (C.d (j + 2) (j + 3)).hom

/-- On an actual two-open cover the literal finite ordered complex of the
positive power line is exact in every positive degree. -/
theorem actualProjectiveLinePositivePower_orderedCech_positiveExact (d : ℕ)
    {m : ℕ} (U : Fin m → (X K).Opens) (hU : iSup U = ⊤) (hm : m ≤ 2) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (lineStructureMorphism K)).obj (M K d)) U) := by
  let := structureHasExt (X K)
  exact positiveExact_of_twoOpen_nativeH1 _ U hU hm
    (actualProjectiveLinePositivePower_native_H1_subsingleton K d)

end WP.AlgebraicGeometry.ProjectiveH1
