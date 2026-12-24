import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLinePowerClosedTestLifting
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveAffineCoverContainingComplement
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCechCokernelBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage

/-! On the original nodal curve, the affine pencil and native vanishing
yield genuine global lifts on a closed test contained in the zero scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}} [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) {genus : ℕ} (P : PrestableFieldFibre q genus)
  (L : X.Modules) {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (f : Y ⟶ X) [IsClosedImmersion f]

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev Power (d : ℕ) := actualZariskiGluedLine O (fun i j => u L O F i j ^ d)
private abbrev Pulled (d : ℕ) := actualZariskiGluedLine (fun i => f ⁻¹ᵁ O i)
  (actualZariskiGluedLine_restrictTransition O (fun i j => u L O F i j ^ d) f)
private abbrev label (i : Fin 2) : Bool := decide (i = 1)

set_option maxHeartbeats 3950000 in
-- Choose the original affine pencil, then compare the two actual ordered cohomology groups.
include P in
/-- If a genuine multiplying section has affine nonvanishing meeting all
original components, then native H¹ vanishing in the lower degree lifts
every evaluation of the upper degree on the original closed test. -/
theorem exists_actualNodalFramedLinePower_closedTest_lift_of_nativeH1_zero
    (hO : iSup O = ⊤) {d e : ℕ} (t : actualZariskiLinePowerSections O (u L O F) e)
    (hAffine : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (u L O F) t))
    (hGeneric : ∀ Z (hZ : Z ∈ irreducibleComponents X),
      hZ.1.genericPoint ∈ actualZariskiLinePowerSections_nonvanishing O (u L O F) t)
    (hTest : actualFramedLinePower_pullbackOpen O (u L O F) f e ⊤ t = 0)
    (hNative : Subsingleton (actualNativeAffineModuleCohomology q (Power L O F d) 1)) :
    ∃ W : X.Opens, IsAffineOpen W ∧ f ⁻¹ᵁ W = ⊤ ∧
      Function.Surjective (fun z : Γ(Power L O F (d + e), ⊤) =>
        actualFramedLinePower_pullbackOpen O (u L O F) f (d + e) W
          (openModuleRestriction (Power L O F (d + e)) le_top z)) := by
  let G := actualZariskiLinePowerSections_nonvanishing O (u L O F) t
  obtain ⟨U, hAff, hU, hG⟩ :=
    exists_actualNodalCurve_twoAffineCover_with_given_open q P G hAffine hGeneric
  let M := Power L O F d
  let _ : M.IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let J := (affineGroundModuleSheafFunctor q).obj M
  have hC : (⨆ i : Fin 2, U (label i)) = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.ge hx)
    cases i
    · exact Opens.mem_iSup.mpr ⟨0, hi⟩
    · exact Opens.mem_iSup.mpr ⟨1, hi⟩
  let D := (actualTwoOpenCechQuotientEquivH1 J U).trans
    (actualAffineModuleCechH1LinearEquivNative q M (fun i => U (label i))
      (fun i => hAff (label i)) hC)
  have hd : Function.Surjective (actualTwoOpenDifference J U) :=
    LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp
      ⟨fun x y => D.injective (hNative.elim _ _)⟩)
  have ht₁ : actualZariskiLinePowerSections_pullback O (u L O F) f e t = 0 := by
    apply Subtype.ext
    funext i
    exact congrArg (fun z => z.val i) hTest
  have hEmpty : f ⁻¹ᵁ G = ⊥ := by
    change f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O (u L O F) t = ⊥
    rw [← actualZariskiLinePowerSections_nonvanishing_pullback O (u L O F) f t, ht₁]
    apply bot_unique
    intro y hy
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    change y ∈ Y.basicOpen (0 : Γ(Y, (⊤ : Y.Opens) ⊓ f ⁻¹ᵁ O i)) at hi
    rwa [Y.basicOpen_zero] at hi
  have hW : f ⁻¹ᵁ U false = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top (f y))
    cases i
    · exact hi
    · have hy : y ∈ f ⁻¹ᵁ G := hG ▸ (show y ∈ f ⁻¹ᵁ U true from hi)
      exact False.elim ((Opens.mem_bot (x := y)).mp (hEmpty ▸ hy))
  have hLocal : actualFramedLinePower_pullbackOpen O (u L O F) f e (U false)
      (openModuleRestriction (Power L O F e) le_top t) = 0 := by
    let A := actualZariskiGluedLine_pullbackAdjoint O (fun i j => u L O F i j ^ e) f
    let k := (homOfLE (show U false ≤ (⊤ : X.Opens) from le_top)).op
    have h := PresheafOfModules.naturality_apply A.val k t
    change actualFramedLinePower_pullbackOpen O (u L O F) f e (U false)
        (openModuleRestriction (Power L O F e) le_top t) =
      (Pulled L O F f e).val.map ((Opens.map f.base).map k.unop).op
        (actualFramedLinePower_pullbackOpen O (u L O F) f e ⊤ t) at h
    rw [hTest, map_zero] at h
    exact h
  have hOverlap : U false ⊓ U true ≤ G := hG ▸ inf_le_right
  refine ⟨U false, hAff false, hW, ?_⟩
  exact actualFramedLinePower_closedTest_lift_of_twoOpenDifference O (u L O F) f q hO
    (fun i j => (actualOpenFrameTransition O F i j).isUnit)
    (actualOpenFrameTransition_diagonal O F)
    (fun i j k => actualOpenFrameTransition_cocycle O F i j k inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
    t U hU (hAff false) hOverlap hd hLocal

set_option maxHeartbeats 1250000 in
-- The original test is entirely contained in the first affine open.
include P in
/-- The lift on the containing affine open is an actual global test value. -/
theorem actualNodalFramedLinePower_globalClosedTest_lift_of_nativeH1_zero
    (hO : iSup O = ⊤) {d e : ℕ} (t : actualZariskiLinePowerSections O (u L O F) e)
    (hAffine : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (u L O F) t))
    (hGeneric : ∀ Z (hZ : Z ∈ irreducibleComponents X),
      hZ.1.genericPoint ∈ actualZariskiLinePowerSections_nonvanishing O (u L O F) t)
    (hTest : actualFramedLinePower_pullbackOpen O (u L O F) f e ⊤ t = 0)
    (hNative : Subsingleton (actualNativeAffineModuleCohomology q (Power L O F d) 1)) :
    Function.Surjective (actualFramedLinePower_pullbackOpen O (u L O F) f (d + e) ⊤) := by
  obtain ⟨W, _, hW, hLift⟩ := exists_actualNodalFramedLinePower_closedTest_lift_of_nativeH1_zero
    q P L O F f hO t hAffine hGeneric hTest hNative
  let M := Power L O F (d + e)
  let N := Pulled L O F f (d + e)
  let a : W ≤ (⊤ : X.Opens) := le_top
  let k : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ (⊤ : X.Opens) := f.preimage_mono a
  let l : f ⁻¹ᵁ (⊤ : X.Opens) ≤ f ⁻¹ᵁ W := by rw [hW]; exact le_top
  intro y
  obtain ⟨z, hz⟩ := hLift (openModuleRestriction N k y)
  refine ⟨z, ?_⟩
  let D := actualZariskiGluedLine_pullbackAdjoint O (fun i j => u L O F i j ^ (d + e)) f
  have h := PresheafOfModules.naturality_apply D.val (homOfLE a).op z
  change actualFramedLinePower_pullbackOpen O (u L O F) f (d + e) W
      (openModuleRestriction M a z) = openModuleRestriction N k
        (actualFramedLinePower_pullbackOpen O (u L O F) f (d + e) ⊤ z) at h
  have he := congrArg (openModuleRestriction N l) (h.symm.trans hz)
  change actualFramedLinePower_pullbackOpen O (u L O F) f (d + e) ⊤ z = y
  simpa only [← openModuleRestriction_trans, openModuleRestriction_refl] using he

end WP.AlgebraicGeometry.MarkedCurves
