import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction

/-! Multiplication and division by a pointwise generating section in the
actual original line-power coordinates on arbitrary opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type}
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)
private abbrev res {U V : X.Opens} (h : V ≤ U) := openCoefficientRestriction (X := X) h
private abbrev R (d : ℕ) {U V : X.Opens} (h : V ≤ U) := openModuleRestriction (power O u d) h

/-- Multiplication on the given open uses the literal coordinate products. -/
def actualZariskiLineOpenPowerSection_mul {V : X.Opens} {d e : ℕ}
    (s : Γ(power O u d, V)) (t : Γ(power O u e, V)) : Γ(power O u (d + e), V) :=
  ⟨fun i => s.val i * t.val i, by
    intro i j
    let ri := res (inf_le_inf_left V (inf_le_left : O i ⊓ O j ≤ O i))
    let rj := res (inf_le_inf_left V (inf_le_right : O i ⊓ O j ≤ O j))
    let r := res (inf_le_right : V ⊓ (O i ⊓ O j) ≤ O i ⊓ O j)
    have hs : ri (s.val i) = r (u i j ^ d) * rj (s.val j) := s.property i j
    have ht : ri (t.val i) = r (u i j ^ e) * rj (t.val j) := t.property i j
    change ri (s.val i * t.val i) = r (u i j ^ (d + e)) * rj (s.val j * t.val j)
    rw [map_mul ri, hs, ht, pow_add, map_mul r, map_mul rj]
    ac_rfl⟩

private abbrev mul {V : X.Opens} {d e : ℕ} (s : Γ(power O u d, V)) (t : Γ(power O u e, V)) :=
  actualZariskiLineOpenPowerSection_mul O u s t

/-- The two products agree under the actual module restriction. -/
theorem actualZariskiLineOpenPowerSection_mul_restrict {V W : X.Opens} (h : W ≤ V) {d e : ℕ}
    (s : Γ(power O u d, V)) (t : Γ(power O u e, V)) :
    R O u (d + e) h (mul O u s t) = mul O u (R O u d h s) (R O u e h t) := by
  apply Subtype.ext
  funext i
  exact map_mul (res (inf_le_inf_right (O i) h)) _ _

set_option maxHeartbeats 1250000 in
-- The inverse uses the unit coefficient on every original frame and their overlaps.
/-- If every original frame coefficient of a section is a unit on the
chosen open, multiplication by that section there is bijective. -/
theorem actualZariskiLineOpenPowerSection_mul_right_bijective {V : X.Opens} {d e : ℕ}
    (t : Γ(power O u e, V)) (ht : ∀ i, IsUnit (t.val i)) :
    Function.Bijective (fun s : Γ(power O u d, V) => mul O u s t) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    funext i
    exact (ht i).mul_right_cancel (congrArg (fun r : Γ(power O u (d + e), V) => r.val i) hab)
  · intro a
    let v (i : ι) : Γ(X, V ⊓ O i) := a.val i * ↑((ht i).unit⁻¹)
    have hv (i : ι) : v i * t.val i = a.val i := by
      dsimp only [v]
      rw [mul_assoc, (ht i).val_inv_mul, mul_one]
    let b : Γ(power O u d, V) := ⟨v, by
      intro i j
      let ri := res (inf_le_inf_left V (inf_le_left : O i ⊓ O j ≤ O i))
      let rj := res (inf_le_inf_left V (inf_le_right : O i ⊓ O j ≤ O j))
      let r := res (inf_le_right : V ⊓ (O i ⊓ O j) ≤ O i ⊓ O j)
      have ha : ri (a.val i) = r (u i j ^ (d + e)) * rj (a.val j) := a.property i j
      have ht' : ri (t.val i) = r (u i j ^ e) * rj (t.val j) := t.property i j
      change ri (v i) = r (u i j ^ d) * rj (v j)
      apply ((ht i).map ri).mul_right_cancel
      rw [← map_mul ri, hv, ha, ← hv j, ht', pow_add, map_mul r, map_mul rj]
      ac_rfl⟩
    exact ⟨b, Subtype.ext (funext hv)⟩

set_option maxHeartbeats 1250000 in
-- The germ criterion is applied after transporting nonvanishing through the original overlap.
/-- On each original frame in a subopen of the true nonvanishing open,
the frame coefficient of the original section is a unit. -/
theorem actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing
    (hu : ∀ i j, IsUnit (u i j)) {e : ℕ} (t : actualZariskiLinePowerSections O u e) {V : X.Opens}
    (hV : V ≤ actualZariskiLinePowerSections_nonvanishing O u t) :
    ∀ i, IsUnit ((R O u e (le_top : V ≤ ⊤) t).val i) := by
  intro i
  let C := actualZariskiLinePowerSections_chartOpen O u t
  have hChart : V ⊓ O i ≤ C i := by
    intro x hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hV hx.1)
    have hJ : x ∈ (⊤ : X.Opens) ⊓ (O i ⊓ O j) :=
      ⟨trivial, hx.2, ((X.basicOpen_le (t.val j)) hj).2⟩
    have h' : x ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓ C j := ⟨hJ, hj⟩
    rw [← actualZariskiLinePowerSections_chartOpen_overlap O u t i j (hu i j)] at h'
    exact h'.2
  let k : V ⊓ O i ≤ (⊤ : X.Opens) ⊓ O i := inf_le_inf_right _ le_top
  change IsUnit (res k (t.val i))
  apply X.toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  apply (X.toRingedSpace.mem_basicOpen _ x hx).mp
  change x ∈ X.basicOpen (res k (t.val i))
  rw [X.basicOpen_res (f := t.val i) (homOfLE k).op]
  exact ⟨hx, hChart hx⟩

end WP.AlgebraicGeometry.MarkedCurves
