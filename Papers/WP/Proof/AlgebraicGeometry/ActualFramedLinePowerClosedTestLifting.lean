import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLinePowerTwoOpenLifting
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineClosedImmersionModuleSections
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers

/-! The original two-open lifting preserves the actual value on a closed test
where the lower power's multiplying section vanishes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X)

private abbrev v (d : ℕ) := fun i j => u i j ^ d
private abbrev Power (d : ℕ) := actualZariskiGluedLine O (v O u d)
private abbrev PullPower (d : ℕ) := actualZariskiGluedLine (fun i => f ⁻¹ᵁ O i)
  (actualZariskiGluedLine_restrictTransition O (v O u d) f)
private abbrev res {V W : X.Opens} (h : W ≤ V) := openCoefficientRestriction (X := X) h

/-- The actual pullback of open sections to the pulled-back transition atlas. -/
def actualFramedLinePower_pullbackOpen (d : ℕ) (U : X.Opens) (z : Γ(Power O u d, U)) :
    Γ(PullPower O u f d, f ⁻¹ᵁ U) :=
  (actualZariskiGluedLine_pullbackAdjoint O (v O u d) f).app U z

private theorem pullback_coeff (d : ℕ) (U : X.Opens) (z : Γ(Power O u d, U)) (i : ι) :
    (actualFramedLinePower_pullbackOpen O u f d U z).val i = f.app (U ⊓ O i) (z.val i) := rfl

private theorem pullback_add (d : ℕ) (U : X.Opens) (x y : Γ(Power O u d, U)) :
    actualFramedLinePower_pullbackOpen O u f d U (x + y) =
      actualFramedLinePower_pullbackOpen O u f d U x +
        actualFramedLinePower_pullbackOpen O u f d U y := by
  apply Subtype.ext
  funext i
  change f.app (U ⊓ O i) (x.val i + y.val i) =
    f.app (U ⊓ O i) (x.val i) + f.app (U ⊓ O i) (y.val i)
  exact (f.app (U ⊓ O i)).hom.map_add _ _

private theorem pullback_mul_zero (U : X.Opens) {d e : ℕ} (x : Γ(Power O u d, U))
    (s : Γ(Power O u e, U)) (hz : actualFramedLinePower_pullbackOpen O u f e U s = 0) :
    actualFramedLinePower_pullbackOpen O u f (d + e) U
      (actualZariskiLineOpenPowerSection_mul O u x s) = 0 := by
  apply Subtype.ext
  funext i
  have h : f.app (U ⊓ O i) (s.val i) = 0 :=
    (pullback_coeff O u f e U s i).symm.trans (congrArg (fun z => z.val i) hz)
  change f.app (U ⊓ O i) (x.val i * s.val i) = 0
  rw [map_mul, h, mul_zero]

set_option maxHeartbeats 1550000 in
-- The two affine section rings and the line frame comparison use the same actual pullback.
/-- Evaluation of an original framed line power on the actual inverse image
of an affine open is surjective for a closed immersion. -/
theorem actualFramedLinePower_pullbackOpen_surjective_of_closedImmersion
    [IsClosedImmersion f] (hO : iSup O = ⊤) (d : ℕ) {U : X.Opens} (hU : IsAffineOpen U)
    (hi : ∀ i, res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
    (hc : ∀ i j k, let V := O i ⊓ (O j ⊓ O k)
      res (show V ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (u i j) *
        res (show V ≤ O j ⊓ O k from inf_le_right) (u j k) =
          res (show V ≤ O i ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (u i k)) :
    Function.Surjective (actualFramedLinePower_pullbackOpen O u f d U) := by
  have hi' (i : ι) : res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl)
      (v O u d i i) = 1 := by
    rw [show v O u d i i = u i i ^ d from rfl, map_pow, hi i, one_pow]
  have hc' (i j k : ι) : let V := O i ⊓ (O j ⊓ O k)
      res (show V ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (v O u d i j) *
        res (show V ≤ O j ⊓ O k from inf_le_right) (v O u d j k) =
          res (show V ≤ O i ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (v O u d i k) := by
    dsimp only [v]
    rw [map_pow, map_pow, map_pow, ← mul_pow, hc i j k]
  let _ : (Power O u d).IsLocallyFree := actualZariskiGluedLine_locallyFree O (v O u d) hi' hc' hO
  let E := actualZariskiGluedLine_pullbackIso O (v O u d) hi' hc' f hO
  have hE : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ E.hom =
      actualZariskiGluedLine_pullbackAdjoint O (v O u d) f := by
    change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (actualZariskiGluedLine_pullbackHom O (v O u d) f) = _
    rw [actualZariskiGluedLine_pullbackHom, Equiv.apply_symm_apply]
  have hSurj := actualAffineClosedImmersion_moduleSection_surjective f hU
    (Power O u d) (PullPower O u f d) E.hom
  rw [hE] at hSurj
  exact hSurj

variable {K : Type} [CommRing K] (q : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 1800000 in
-- On the closed test the correction terms vanish by evaluating their genuine coefficients.
/-- When the multiplying section pulls back to zero on a closed test in the first
affine open, every test value of the upper power lifts to a genuine global section. -/
theorem actualFramedLinePower_closedTest_lift_of_twoOpenDifference
    [IsClosedImmersion f] (hO : iSup O = ⊤) (hu : ∀ i j, IsUnit (u i j))
    (hi : ∀ i, res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
    (hc : ∀ i j k, let V := O i ⊓ (O j ⊓ O k)
      res (show V ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (u i j) *
        res (show V ≤ O j ⊓ O k from inf_le_right) (u j k) =
          res (show V ≤ O i ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (u i k))
    {d e : ℕ} (t : actualZariskiLinePowerSections O u e)
    (U : Bool → X.Opens) (hU : iSup U = ⊤) (hAff : IsAffineOpen (U false))
    (hOverlap : U false ⊓ U true ≤ actualZariskiLinePowerSections_nonvanishing O u t)
    (hd : Function.Surjective (actualTwoOpenDifference ((affineGroundModuleSheafFunctor q).obj
      (Power O u d)) U))
    (ht : actualFramedLinePower_pullbackOpen O u f e (U false)
      (openModuleRestriction (Power O u e) le_top t) = 0) :
    Function.Surjective (fun z : Γ(Power O u (d + e), ⊤) =>
      actualFramedLinePower_pullbackOpen O u f (d + e) (U false)
        (openModuleRestriction (Power O u (d + e)) le_top z)) := by
  intro z
  obtain ⟨w, hw⟩ := actualFramedLinePower_pullbackOpen_surjective_of_closedImmersion
    O u f hO (d + e) hAff hi hc z
  obtain ⟨b, a, ha⟩ :=
    exists_actualZariskiLinePower_lift_modulo_section O u q hu t U hU hOverlap hd w
  refine ⟨b, ?_⟩
  change actualFramedLinePower_pullbackOpen O u f (d + e) (U false)
    (openModuleRestriction (Power O u (d + e)) le_top b) = z
  rw [ha, pullback_add, pullback_mul_zero O u f (U false) a _ ht, add_zero, hw]

end WP.AlgebraicGeometry.MarkedCurves
