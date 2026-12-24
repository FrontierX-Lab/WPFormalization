import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLinePowerSectionPencilRecurrence

/-! Exactness in the first two positions of the Koszul sequence of actual sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {X : Scheme.{0}} {ι R : Type} [CommRing R]
    (p : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev P (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)
private abbrev res (d : ℕ) {V W : X.Opens} (h : W ≤ V) := openModuleRestriction (P O u d) h
private abbrev mul {V : X.Opens} {d e : ℕ} (a : Γ(P O u d, V)) (b : Γ(P O u e, V)) :=
  actualZariskiLineOpenPowerSection_mul O u a b

private theorem mul_exchange {V : X.Opens} {d e : ℕ} (a : Γ(P O u d, V)) (b c : Γ(P O u e, V)) :
    mul O u (mul O u a b) c = mul O u (mul O u a c) b := by
  apply Subtype.ext
  funext i
  exact mul_right_comm _ _ _

private theorem divide {n d : ℕ} {W : X.Opens} (s t : Γ(P O u d, W))
    (a b : Γ(P O u (n + d), W)) (hs : ∀ i, IsUnit (s.val i))
    (h : mul O u a s = mul O u b t) :
    ∃ x : Γ(P O u n, W), mul O u x s = b ∧ mul O u x t = a := by
  obtain ⟨x, hx⟩ :=
    (actualZariskiLineOpenPowerSection_mul_right_bijective O u (d := n) s hs).2 b
  change mul O u x s = b at hx
  refine ⟨x, hx, ?_⟩
  apply (actualZariskiLineOpenPowerSection_mul_right_bijective O u (d := n + d) s hs).1
  change mul O u (mul O u x t) s = mul O u a s
  rw [mul_exchange, hx, h]

private theorem zero_on {n d : ℕ} (x : Γ(P O u n, ⊤)) (s : Γ(P O u d, ⊤))
    (hu : ∀ i j, IsUnit (u i j)) (h : mul O u x s = 0) :
    res O u n (le_top : actualZariskiLinePowerSections_nonvanishing O u s ≤ ⊤) x = 0 := by
  let V := actualZariskiLinePowerSections_nonvanishing O u s
  let sV := res O u d (le_top : V ≤ ⊤) s
  have hsV : ∀ i, IsUnit (sV.val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu s le_rfl
  apply (actualZariskiLineOpenPowerSection_mul_right_bijective O u (d := n) sV hsV).1
  change mul O u (res O u n (le_top : V ≤ ⊤) x) (res O u d (le_top : V ≤ ⊤) s) =
    mul O u (0 : Γ(P O u n, V)) sV
  have he := congrArg (res O u (n + d) (le_top : V ≤ ⊤)) h
  rw [actualZariskiLineOpenPowerSection_mul_restrict, map_zero] at he
  refine he.trans ?_
  apply Subtype.ext
  funext i
  exact (zero_mul _).symm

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

private theorem equal_of_two {n : ℕ} (U : Bool → X.Opens) (hU : iSup U = ⊤)
    (a b : Γ(P O u n, ⊤))
    (ha : res O u n (le_top : U false ≤ ⊤) a = res O u n le_top b)
    (hb : res O u n (le_top : U true ≤ ⊤) a = res O u n le_top b) :
    a = b := by
  let F := (affineGroundModuleSheafFunctor p).obj (P O u n)
  apply (actualTwoOpenTopSectionsEquivKernel F U hU).injective
  exact Subtype.ext (Prod.ext ha hb)

theorem koszul_detect (hu : ∀ i j, IsUnit (u i j))
    {n d : ℕ} (s t : actualZariskiLinePowerSections O u d)
    (hCover : actualZariskiLinePowerSections_nonvanishing O u s ⊔
      actualZariskiLinePowerSections_nonvanishing O u t = ⊤)
    (x : actualZariskiLinePowerSections O u n)
    (hs : actualZariskiLinePowerSections_mul O u x s = 0)
    (ht : actualZariskiLinePowerSections_mul O u x t = 0) :
    x = 0 := by
  let V := actualZariskiLinePowerSections_nonvanishing O u s
  let W := actualZariskiLinePowerSections_nonvanishing O u t
  let U : Bool → X.Opens | false => V | true => W
  have hU : iSup U = ⊤ := by simpa only [iSup_bool_eq, U, sup_comm] using hCover
  apply equal_of_two p O u U hU
  · rw [map_zero]
    exact zero_on O u x s hu hs
  · rw [map_zero]
    exact zero_on O u x t hu ht

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
-- The two restrictions of the section and both products use different line powers.
/-- Every relation between the pencil sections is obtained by the Koszul map. -/
theorem koszul_relation (hu : ∀ i j, IsUnit (u i j))
    {n d : ℕ} (s t : actualZariskiLinePowerSections O u d)
    (hCover : actualZariskiLinePowerSections_nonvanishing O u s ⊔
      actualZariskiLinePowerSections_nonvanishing O u t = ⊤)
    (a b : actualZariskiLinePowerSections O u (n + d))
    (h : actualZariskiLinePowerSections_mul O u a s =
      actualZariskiLinePowerSections_mul O u b t) :
    ∃ x : actualZariskiLinePowerSections O u n,
      actualZariskiLinePowerSections_mul O u x t = a ∧
      actualZariskiLinePowerSections_mul O u x s = b := by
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
  have hsV : ∀ i, IsUnit (sV.val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu s le_rfl
  have htW : ∀ i, IsUnit (tW.val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu t le_rfl
  have hsD : ∀ i, IsUnit (sD.val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu s inf_le_left
  have hx (Y : X.Opens) :
      mul O u (res O u (n + d) (le_top : Y ≤ ⊤) a) (res O u d le_top s) =
        mul O u (res O u (n + d) (le_top : Y ≤ ⊤) b) (res O u d le_top t) := by
    change mul O u a s = mul O u b t at h
    have he := congrArg (res O u _ (le_top : Y ≤ ⊤)) h
    rw [actualZariskiLineOpenPowerSection_mul_restrict,
      actualZariskiLineOpenPowerSection_mul_restrict] at he
    exact he
  obtain ⟨v, hv, hv'⟩ := divide O u sV tV _ _ hsV (hx V)
  obtain ⟨w, hw, hw'⟩ := divide O u tW sW _ _ htW (hx W).symm
  have hD : res O u n (inf_le_left : D ≤ V) v = res O u n (inf_le_right : D ≤ W) w := by
    apply (actualZariskiLineOpenPowerSection_mul_right_bijective O u (d := n) sD hsD).1
    have eV := congrArg (res O u _ (inf_le_left : D ≤ V)) hv
    have eW := congrArg (res O u _ (inf_le_right : D ≤ W)) hw'
    dsimp only [sV, sW] at eV eW
    rw [actualZariskiLineOpenPowerSection_mul_restrict, ← openModuleRestriction_trans,
      ← openModuleRestriction_trans] at eV eW
    exact eV.trans eW.symm
  obtain ⟨x, hvx, hwx⟩ := glue p O u U hU v w hD
  refine ⟨x, ?_, ?_⟩
  · change mul O u x t = a
    apply equal_of_two p O u U hU
    · rw [actualZariskiLineOpenPowerSection_mul_restrict, hvx]
      exact hv'
    · rw [actualZariskiLineOpenPowerSection_mul_restrict, hwx]
      exact hw
  · change mul O u x s = b
    apply equal_of_two p O u U hU
    · rw [actualZariskiLineOpenPowerSection_mul_restrict, hvx]
      exact hv
    · rw [actualZariskiLineOpenPowerSection_mul_restrict, hwx]
      exact hw'

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
