import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineOpenPowerMultiplication
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenGlobalSectionsBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechDifferenceFromH1
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections

/-! The true two-section pencil gives a multiplication recurrence via the
Čech difference on its two actual nonvanishing opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι R : Type} [CommRing R]
    (p : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev P (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)
private abbrev res (d : ℕ) {V W : X.Opens} (h : W ≤ V) := openModuleRestriction (P O u d) h
private abbrev mul {V : X.Opens} {d e : ℕ} (a : Γ(P O u d, V)) (b : Γ(P O u e, V)) :=
  actualZariskiLineOpenPowerSection_mul O u a b

private theorem mul_add {V : X.Opens} {d e : ℕ} (a b : Γ(P O u d, V)) (c : Γ(P O u e, V)) :
    mul O u (a + b) c = mul O u a c + mul O u b c := by
  apply Subtype.ext
  funext i
  exact add_mul _ _ _

private theorem mul_sub {V : X.Opens} {d e : ℕ} (a b : Γ(P O u d, V)) (c : Γ(P O u e, V)) :
    mul O u (a - b) c = mul O u a c - mul O u b c := by
  apply Subtype.ext
  funext i
  exact sub_mul _ _ _

private theorem mul_neg {V : X.Opens} {d e : ℕ} (a : Γ(P O u d, V)) (b : Γ(P O u e, V)) :
    mul O u (-a) b = -mul O u a b := by
  apply Subtype.ext
  funext i
  exact neg_mul _ _

private theorem mul_exchange {V : X.Opens} {d e : ℕ} (a : Γ(P O u d, V)) (b c : Γ(P O u e, V)) :
    mul O u (mul O u a b) c = mul O u (mul O u a c) b := by
  apply Subtype.ext
  funext i
  exact mul_right_comm _ _ _

include p

private theorem glue {d : ℕ} (U : Bool → X.Opens) (hU : iSup U = ⊤)
    (a : Γ(P O u d, U false)) (b : Γ(P O u d, U true))
    (h : res O u d (inf_le_left : U false ⊓ U true ≤ U false) a =
      res O u d (inf_le_right : U false ⊓ U true ≤ U true) b) :
    ∃ z : Γ(P O u d, ⊤), res O u d (le_top : U false ≤ ⊤) z = a ∧
      res O u d (le_top : U true ≤ ⊤) z = b := by
  let F := (affineGroundModuleSheafFunctor p).obj (P O u d)
  have hC : actualTwoOpenDifference F U (a, b) = 0 := sub_eq_zero.mpr h.symm
  exact exists_topSection_of_actualTwoOpenDifference_zero F U hU hC

set_option maxRecDepth 4300 in
set_option maxHeartbeats 5500000 in
-- The Čech correction lives in degree n, two degrees below the desired section.
/-- Two original degree-d sections with covering nonvanishing opens
multiply degree n+d onto degree n+d+d whenever the actual H¹ in degree n vanishes. -/
theorem actualZariskiLinePowerSection_pencil_recurrence [HasExt.{0} (AdditiveSheaves X)]
    (hu : ∀ i j, IsUnit (u i j)) {d n : ℕ} (s t : actualZariskiLinePowerSections O u d)
    (hCover : actualZariskiLinePowerSections_nonvanishing O u s ⊔
      actualZariskiLinePowerSections_nonvanishing O u t = ⊤)
    (hH1 : Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj (P O u n)).H 1))
    (w : actualZariskiLinePowerSections O u ((n + d) + d)) :
    ∃ a b : actualZariskiLinePowerSections O u (n + d),
      actualZariskiLinePowerSections_mul O u a s +
        actualZariskiLinePowerSections_mul O u b t = w := by
  let V := actualZariskiLinePowerSections_nonvanishing O u s
  let W := actualZariskiLinePowerSections_nonvanishing O u t
  let D := V ⊓ W
  let U : Bool → X.Opens | false => V | true => W
  have hU : iSup U = ⊤ := by simpa only [iSup_bool_eq, U, sup_comm] using hCover
  let sV := res O u d (le_top : V ≤ ⊤) s
  let sW := res O u d (le_top : W ≤ ⊤) s
  let tV := res O u d (le_top : V ≤ ⊤) t
  let tW := res O u d (le_top : W ≤ ⊤) t
  let sD := res O u d (le_top : D ≤ ⊤) s
  let tD := res O u d (le_top : D ≤ ⊤) t
  let wV := res O u ((n + d) + d) (le_top : V ≤ ⊤) w
  let wW := res O u ((n + d) + d) (le_top : W ≤ ⊤) w
  let wD := res O u ((n + d) + d) (le_top : D ≤ ⊤) w
  have hsV : ∀ i, IsUnit (sV.val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu s le_rfl
  have htW : ∀ i, IsUnit (tW.val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu t le_rfl
  have htD : ∀ i, IsUnit (tD.val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu t inf_le_right
  obtain ⟨aV, haV⟩ :=
    (actualZariskiLineOpenPowerSection_mul_right_bijective O u (d := n + d) sV hsV).2 wV
  obtain ⟨bW, hbW⟩ :=
    (actualZariskiLineOpenPowerSection_mul_right_bijective O u (d := n + d) tW htW).2 wW
  change mul O u aV sV = wV at haV
  change mul O u bW tW = wW at hbW
  let aD := res O u (n + d) (inf_le_left : D ≤ V) aV
  let bD := res O u (n + d) (inf_le_right : D ≤ W) bW
  have hsVD : res O u d (inf_le_left : D ≤ V) sV = sD :=
    (openModuleRestriction_trans _ (le_top : V ≤ ⊤) inf_le_left s).symm
  have hsWD : res O u d (inf_le_right : D ≤ W) sW = sD :=
    (openModuleRestriction_trans _ (le_top : W ≤ ⊤) inf_le_right s).symm
  have htVD : res O u d (inf_le_left : D ≤ V) tV = tD :=
    (openModuleRestriction_trans _ (le_top : V ≤ ⊤) inf_le_left t).symm
  have htWD : res O u d (inf_le_right : D ≤ W) tW = tD :=
    (openModuleRestriction_trans _ (le_top : W ≤ ⊤) inf_le_right t).symm
  have haD : mul O u aD sD = wD := by
    have h := congrArg (res O u _ (inf_le_left : D ≤ V)) haV
    rw [actualZariskiLineOpenPowerSection_mul_restrict, hsVD, ← openModuleRestriction_trans] at h
    exact h
  have hbD : mul O u bD tD = wD := by
    have h := congrArg (res O u _ (inf_le_right : D ≤ W)) hbW
    rw [actualZariskiLineOpenPowerSection_mul_restrict, htWD, ← openModuleRestriction_trans] at h
    exact h
  obtain ⟨c, hc⟩ := (actualZariskiLineOpenPowerSection_mul_right_bijective O u (d := n) tD htD).2 aD
  change mul O u c tD = aD at hc
  have hc' : mul O u c sD = bD := by
    apply (actualZariskiLineOpenPowerSection_mul_right_bijective O u (d := n + d) tD htD).1
    change mul O u (mul O u c sD) tD = mul O u bD tD
    rw [mul_exchange, hc, haD, hbD]
  let F := (affineGroundModuleSheafFunctor p).obj (P O u n)
  obtain ⟨zV, zW, hC⟩ := exists_twoOpenCech_difference_of_nativeH1_zero
    ((forgetCoefficients (J := Opens.grothendieckTopology X)).obj F) hH1 U hU c
  let cV : Γ(P O u n, V) := zV
  let cW : Γ(P O u n, W) := zW
  change res O u n (inf_le_right : D ≤ W) cW - res O u n (inf_le_left : D ≤ V) cV = c at hC
  let a₀ := aV + mul O u cV tV
  let a₁ := mul O u cW tW
  let b₀ := -mul O u cV sV
  let b₁ := bW - mul O u cW sW
  have ha : res O u (n + d) (inf_le_left : D ≤ V) a₀ =
      res O u (n + d) (inf_le_right : D ≤ W) a₁ := by
    dsimp only [a₀, a₁]
    rw [map_add, actualZariskiLineOpenPowerSection_mul_restrict,
      actualZariskiLineOpenPowerSection_mul_restrict, htVD, htWD,
      show res O u _ inf_le_left aV = aD from rfl,
      ← hc, ← mul_add]
    congr 1
    exact (sub_eq_iff_eq_add.mp hC).symm
  have hb : res O u (n + d) (inf_le_left : D ≤ V) b₀ =
      res O u (n + d) (inf_le_right : D ≤ W) b₁ := by
    dsimp only [b₀, b₁]
    rw [map_neg, map_sub, actualZariskiLineOpenPowerSection_mul_restrict,
      actualZariskiLineOpenPowerSection_mul_restrict, hsVD, hsWD,
      show res O u _ inf_le_right bW = bD from rfl, ← hc', ← mul_sub, ← mul_neg]
    congr 1
    rw [sub_eq_iff_eq_add.mp hC]
    abel
  obtain ⟨a, ha₀, ha₁⟩ := glue p O u U hU a₀ a₁ ha
  obtain ⟨b, hb₀, hb₁⟩ := glue p O u U hU b₀ b₁ hb
  refine ⟨a, b, ?_⟩
  change mul O u a s + mul O u b t = w
  let G := (affineGroundModuleSheafFunctor p).obj (P O u ((n + d) + d))
  apply (actualTwoOpenTopSectionsEquivKernel G U hU).injective
  apply Subtype.ext
  apply Prod.ext
  · change res O u _ (le_top : V ≤ ⊤) (mul O u a s + mul O u b t) = wV
    rw [map_add, actualZariskiLineOpenPowerSection_mul_restrict,
      actualZariskiLineOpenPowerSection_mul_restrict, ha₀, hb₀]
    change mul O u a₀ sV + mul O u b₀ tV = wV
    dsimp only [a₀, b₀]
    rw [mul_add, mul_neg, mul_exchange O u cV tV sV, haV]
    abel
  · change res O u _ (le_top : W ≤ ⊤) (mul O u a s + mul O u b t) = wW
    rw [map_add, actualZariskiLineOpenPowerSection_mul_restrict,
      actualZariskiLineOpenPowerSection_mul_restrict, ha₁, hb₁]
    change mul O u a₁ sW + mul O u b₁ tW = wW
    dsimp only [a₁, b₁]
    rw [mul_sub, mul_exchange O u cW tW sW, hbW]
    abel

end WP.AlgebraicGeometry.MarkedCurves
