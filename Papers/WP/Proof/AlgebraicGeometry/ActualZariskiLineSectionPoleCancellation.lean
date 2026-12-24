import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRing
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenResidueSectionLift
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections

/-! A true local equality of powers cancels a simple rational coefficient
on the common open, and gives an actual section of the original line power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev powerLine (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)
private abbrev rr {W Z : X.Opens} (h : W ≤ Z) := (X.presheaf.map (homOfLE h).op).hom

/-- The power on any actual original open raises every original
local coefficient to the specified power. -/
def actualZariskiLineSection_power {W : X.Opens} {d : ℕ} (m : ℕ)
    (s : Γ(powerLine O u d, W)) : Γ(powerLine O u (d * m), W) :=
  ⟨fun i => s.val i ^ m, by
    intro i j
    have he := s.property i j
    change rr (inf_le_inf_left _ inf_le_left) (s.val i) =
      rr (inf_le_right : W ⊓ (O i ⊓ O j) ≤ O i ⊓ O j) (u i j ^ d) *
        rr (inf_le_inf_left _ inf_le_right) (s.val j) at he
    change rr (inf_le_inf_left _ inf_le_left) (s.val i ^ m) =
      rr (inf_le_right : W ⊓ (O i ⊓ O j) ≤ O i ⊓ O j) (u i j ^ (d * m)) *
        rr (inf_le_inf_left _ inf_le_right) (s.val j ^ m)
    rw [map_pow, he, mul_pow, ← map_pow, ← pow_mul, map_pow (rr (inf_le_inf_left _ inf_le_right))]⟩

variable
  (diag : ∀ i, rr (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
  (cocycle : ∀ i j k,
    let T := O i ⊓ (O j ⊓ O k)
    rr (show T ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u i j) *
      rr (show T ≤ O j ⊓ O k from inf_le_right) (u j k) =
      rr (show T ≤ O i ⊓ O k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u i k))

include diag in
private theorem powerDiag (d : ℕ) (i : ι) :
    rr (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i ^ d) = 1 := by
  rw [map_pow, diag, one_pow]

include cocycle in
private theorem powerCocycle (d : ℕ) (i j k : ι) :
    let T := O i ⊓ (O j ⊓ O k)
    rr (show T ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u i j ^ d) *
      rr (show T ≤ O j ⊓ O k from inf_le_right) (u j k ^ d) =
      rr (show T ≤ O i ⊓ O k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u i k ^ d) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow, cocycle]

private abbrev frame (d : ℕ) {V : X.Opens} {i : ι} (hV : V ≤ O i) :=
  actualZariskiGluedLine_sectionFrame O (fun i j => u i j ^ d)
    (powerDiag O u diag d) (powerCocycle O u cocycle d) hV

/-- The section power is the literal coefficient power in every
original local frame of the original line. -/
theorem actualZariskiLineSection_power_frame {W : X.Opens} {i : ι} (h : W ≤ O i)
    {d : ℕ} (m : ℕ) (s : Γ(powerLine O u d, W)) :
    frame O u diag cocycle (d * m) h (actualZariskiLineSection_power O u m s) =
      (frame O u diag cocycle d h s) ^ m := by
  change rr (le_inf le_rfl h) (s.val i ^ m) = (rr (le_inf le_rfl h) (s.val i)) ^ m
  rw [map_pow]

private theorem powerFrame_restrict (d : ℕ) {V W : X.Opens} {i : ι}
    (h : V ≤ O i) (k : W ≤ V) (s : Γ(powerLine O u d, V)) :
    frame O u diag cocycle d (k.trans h) (openModuleRestriction (powerLine O u d) k s) =
      rr k (frame O u diag cocycle d h s) :=
  actualZariskiGluedLine_sectionFrame_restrict O (fun i j => u i j ^ d)
    (powerDiag O u diag d) (powerCocycle O u cocycle d) h k s

private theorem sectionPower_restrict {W Z : X.Opens} (h : W ≤ Z)
    {d : ℕ} (m : ℕ) (s : Γ(powerLine O u d, Z)) :
    openModuleRestriction (powerLine O u (d * m)) h (actualZariskiLineSection_power O u m s) =
      actualZariskiLineSection_power O u m (openModuleRestriction (powerLine O u d) h s) := by
  apply Subtype.ext
  funext i
  exact map_pow (rr (inf_le_inf_right (O i) h)) (s.val i) m

set_option maxHeartbeats 1300000 in
-- Glue the two actual original sections after cancelling genuine inverse coefficients.
/-- Let two opens cover the original curve. If their original functions
are inverse on the overlap and a true framed section power is divisible
on the second open by the prescribed pole power, then the modified
section glues on the original curve. -/
theorem exists_actualZariskiLinePowerSection_of_localPoleCancellation
    {K : Type} [Field K] (q : X ⟶ Spec (CommRingCat.of K)) {P V : X.Opens} (hCover : P ⊔ V = ⊤)
    {i : ι} (hV : V ≤ O i) {d : ℕ} (m n : ℕ) (s : actualZariskiLinePowerSections O u d)
    (a : Γ(X, P)) (b c : Γ(X, V))
    (hInv : rr (inf_le_left : P ⊓ V ≤ P) a * rr (inf_le_right : P ⊓ V ≤ V) b = 1)
    (hc : (frame O u diag cocycle d hV
      (openModuleRestriction (powerLine O u d) le_top s)) ^ m = c * b ^ n) :
    ∃ t : actualZariskiLinePowerSections O u (d * m),
      openModuleRestriction (powerLine O u (d * m)) (le_top : P ≤ ⊤) t =
        a ^ n • openModuleRestriction (powerLine O u (d * m)) le_top
          (actualZariskiLineSection_power O u m s) ∧
      frame O u diag cocycle (d * m) hV
        (openModuleRestriction (powerLine O u (d * m)) le_top t) = c := by
  let M := powerLine O u (d * m)
  let F := (affineGroundModuleSheafFunctor q).obj M
  let U : Bool → X.Opens
    | false => P
    | true => V
  have hU : iSup U = ⊤ := by simpa only [iSup_bool_eq, U, sup_comm] using hCover
  let sP : Γ(M, P) := a ^ n • openModuleRestriction M le_top
    (actualZariskiLineSection_power O u m s)
  let sV : Γ(M, V) := (frame O u diag cocycle (d * m) hV).symm c
  have hCompat : openModuleRestriction M (inf_le_left : P ⊓ V ≤ P) sP =
      openModuleRestriction M (inf_le_right : P ⊓ V ≤ V) sV := by
    apply (frame O u diag cocycle (d * m) (inf_le_right.trans hV)).injective
    change frame O u diag cocycle (d * m) (inf_le_right.trans hV)
      (openModuleRestriction M inf_le_left (a ^ n • openModuleRestriction M le_top
        (actualZariskiLineSection_power O u m s))) = _
    rw [map_smulₛₗ, map_pow, map_smul]
    rw [← openModuleRestriction_trans M (le_top : P ≤ ⊤) (inf_le_left : P ⊓ V ≤ P),
      openModuleRestriction_trans M (le_top : V ≤ ⊤) (inf_le_right : P ⊓ V ≤ V)]
    rw [sectionPower_restrict]
    change _ = frame O u diag cocycle (d * m) (inf_le_right.trans hV)
      (openModuleRestriction M inf_le_right sV)
    rw [powerFrame_restrict O u diag cocycle (d * m) hV inf_le_right,
      powerFrame_restrict O u diag cocycle (d * m) hV inf_le_right,
      actualZariskiLineSection_power_frame, hc, map_mul, map_pow]
    change (rr (inf_le_left : P ⊓ V ≤ P) a) ^ n *
      (rr (inf_le_right : P ⊓ V ≤ V) c * (rr (inf_le_right : P ⊓ V ≤ V) b) ^ n) = _
    have he : frame O u diag cocycle (d * m) hV sV = c :=
      (frame O u diag cocycle _ hV).apply_symm_apply _
    rw [he]
    calc
      _ = (rr (inf_le_left : P ⊓ V ≤ P) a * rr (inf_le_right : P ⊓ V ≤ V) b) ^ n *
          rr (inf_le_right : P ⊓ V ≤ V) c := by rw [mul_pow]; ac_rfl
      _ = _ := by rw [hInv, one_pow, one_mul]
  have hδ : actualTwoOpenDifference F U (sP, sV) = 0 := sub_eq_zero.mpr hCompat.symm
  obtain ⟨t, hP, hV'⟩ := exists_topSection_of_actualTwoOpenDifference_zero F U hU hδ
  refine ⟨t, hP, ?_⟩
  change openModuleRestriction M (le_top : V ≤ ⊤) t = sV at hV'
  rw [hV']
  exact (frame O u diag cocycle _ hV).apply_symm_apply _

end WP.AlgebraicGeometry.MarkedCurves
