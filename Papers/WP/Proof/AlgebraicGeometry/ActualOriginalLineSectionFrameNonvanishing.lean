import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction

/-! Genuine nonvanishing is detected by the actual coefficient in any
of the original local frames on the same original open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ}

private abbrev line := actualZariskiGluedLine O (fun i j => u i j ^ d)
private abbrev rr {W Z : X.Opens} (h : W ≤ Z) := openCoefficientRestriction h

variable
  (diag : ∀ i, rr (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i ^ d) = 1)
  (cocycle : ∀ i j k,
    let T := O i ⊓ (O j ⊓ O k)
    rr (show T ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u i j ^ d) *
      rr (show T ≤ O j ⊓ O k from inf_le_right) (u j k ^ d) =
      rr (show T ≤ O i ⊓ O k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u i k ^ d))

/-- The literal original frame coefficient reads the actual
nonvanishing chart by restriction on any smaller original open. -/
theorem actualZariskiLinePowerSections_basicOpen_frame {V : X.Opens} {i : ι} (h : V ≤ O i)
    (s : actualZariskiLinePowerSections O u d) :
    X.basicOpen (actualZariskiGluedLine_sectionFrame O (fun i j => u i j ^ d)
      diag cocycle h (openModuleRestriction (line (d := d) O u) le_top s)) =
        V ⊓ actualZariskiLinePowerSections_chartOpen O u s i := by
  let h₀ : V ≤ (⊤ : X.Opens) ⊓ O i := le_inf le_top h
  have hFrame : actualZariskiGluedLine_sectionFrame O (fun i j => u i j ^ d)
      diag cocycle h (openModuleRestriction (line (d := d) O u) le_top s) =
        rr h₀ (s.val i) := by
    let k : V ≤ V ⊓ O i := le_inf le_rfl h
    let l : V ⊓ O i ≤ (⊤ : X.Opens) ⊓ O i := inf_le_inf_right _ le_top
    change rr k (rr l (s.val i)) = _
    have hK : k.trans l = h₀ := Subsingleton.elim _ _
    have hh := openCoefficientRestriction_trans (X := X) l k
    rw [hK] at hh
    exact congrArg (fun z : Γ(X, (⊤ : X.Opens) ⊓ O i) →+* Γ(X, V) => z (s.val i)) hh.symm
  rw [hFrame]
  exact X.basicOpen_res (f := s.val i) (homOfLE h₀).op

set_option maxHeartbeats 800000 in
-- Compare the original overlaps of all frame charts using their actual transition units.
/-- On each original frame subopen genuine global nonvanishing is
exactly the basic open of the actual frame coefficient. -/
theorem actualZariskiLinePowerSections_nonvanishing_restrict_frame
    (hu : ∀ i j, IsUnit (u i j)) {V : X.Opens} {i : ι} (h : V ≤ O i)
    (s : actualZariskiLinePowerSections O u d) :
    V ⊓ actualZariskiLinePowerSections_nonvanishing O u s =
      X.basicOpen (actualZariskiGluedLine_sectionFrame O (fun i j => u i j ^ d)
        diag cocycle h (openModuleRestriction (line (d := d) O u) le_top s)) := by
  rw [actualZariskiLinePowerSections_basicOpen_frame]
  let U := actualZariskiLinePowerSections_chartOpen O u s
  apply le_antisymm _ (inf_le_inf le_rfl (le_iSup U i))
  intro x hx
  have hxV : x ∈ V := hx.1
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx.2
  have hOj : U j ≤ O j := (X.basicOpen_le _).trans inf_le_right
  have hOverlap : x ∈ (⊤ : X.Opens) ⊓ (O i ⊓ O j) := ⟨trivial, h hxV, hOj hj⟩
  have hInside : x ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓ U j := ⟨hOverlap, hj⟩
  rw [← actualZariskiLinePowerSections_chartOpen_overlap O u s i j (hu i j)] at hInside
  exact ⟨hxV, hInside.2⟩

include diag cocycle

set_option maxHeartbeats 850000 in
-- A positive power of the actual regular coefficient is a factor on each original chart.
/-- If an actual section acquires a positive scalar power on an
original open, its nonvanishing there lies in that scalar's basic open. -/
theorem actualZariskiLinePowerSections_nonvanishing_le_of_scaledRestriction
    (hu : ∀ i j, IsUnit (u i j)) {P : X.Opens}
    (s t : actualZariskiLinePowerSections O u d) (a : Γ(X, P)) {n : ℕ} (hn : 0 < n)
    (ha : openModuleRestriction (line (d := d) O u) (le_top : P ≤ ⊤) t =
      a ^ n • openModuleRestriction (line (d := d) O u) (le_top : P ≤ ⊤) s) :
    P ⊓ actualZariskiLinePowerSections_nonvanishing O u t ≤ X.basicOpen a := by
  let M := line (d := d) O u
  intro x hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx.2
  let B := P ⊓ O j
  let E := actualZariskiGluedLine_sectionFrame O (fun i j => u i j ^ d)
    diag cocycle (inf_le_right : B ≤ O j)
  let k : B ≤ P := inf_le_left
  have hBj : x ∈ B := ⟨hx.1, (X.basicOpen_le _).trans inf_le_right hj⟩
  have he : E (openModuleRestriction M (le_top : B ≤ ⊤) t) =
      (rr k a) ^ n * E (openModuleRestriction M le_top s) := by
    rw [openModuleRestriction_trans M (le_top : P ≤ ⊤) k, ha, map_smulₛₗ, map_pow, map_smul]
    change (rr k a) ^ n * E (openModuleRestriction M k (openModuleRestriction M le_top s)) = _
    rw [← openModuleRestriction_trans]
  have hNonvan : x ∈ X.basicOpen (E (openModuleRestriction M (le_top : B ≤ ⊤) t)) := by
    rw [← actualZariskiLinePowerSections_nonvanishing_restrict_frame O u diag cocycle hu
      inf_le_right]
    exact ⟨hBj, hx.2⟩
  rw [he, X.basicOpen_mul, X.basicOpen_pow _ hn, X.basicOpen_res (f := a) (homOfLE k).op] at hNonvan
  exact hNonvan.1.2

end WP.AlgebraicGeometry.MarkedCurves
