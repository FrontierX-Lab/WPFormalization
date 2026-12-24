import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjDenominators

/-! A basic open inside a genuine nonvanishing chart is itself the
nonvanishing open of an actual positive section of the original line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type} [Finite ι]
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ}
  (s : actualZariskiLinePowerSections O u d)

private abbrev W := actualZariskiLinePowerSections_nonvanishing O u s
private abbrev V (i : ι) := actualZariskiLinePowerSections_chartOpen O u s i
private abbrev res {U V : X.Opens} (h : V ≤ U) := (X.presheaf.map (homOfLE h).op).hom
private abbrev vChart (i : ι) : V O u s i ≤ (⊤ : X.Opens) ⊓ O i := X.basicOpen_le (s.val i)
private abbrev vWhole (i : ι) : V O u s i ≤ W O u s := le_iSup (V O u s) i

omit [Finite ι] in
private theorem coefficient_cast {a b : ℕ} (h : a = b)
    (s : actualZariskiLinePowerSections O u a) (i : ι) :
    ((h ▸ s : actualZariskiLinePowerSections O u b)).val i = s.val i := by
  subst b
  rfl

set_option maxHeartbeats 1500000 in
-- The additional original factor forces vanishing outside the initial genuine chart.
/-- A regular function on an original positive nonvanishing open
lifts to a positive homogeneous section. Its whole actual nonvanishing
open is precisely that function's basic open on the original scheme. -/
theorem exists_actualLinePowerSection_basicOpen
    (hAffine : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j)) (hd : 0 < d) (r : Γ(X, W O u s)) :
    ∃ (n : ℕ) (_ : 0 < n) (_ : 0 < n * d) (t : actualZariskiLinePowerSections O u (n * d)),
      actualZariskiLinePowerSections_nonvanishing O u t = X.basicOpen r ∧
        ∀ i, res (vChart O u s i) (t.val i) =
          res (vChart O u s i) (s.val i) ^ n * res (vWhole O u s i) r := by
  obtain ⟨k, a, ha⟩ :=
    actualZariskiLineSectionProj_exists_global_numerator O u s hAffine hOverlap hu r
  let n := k + 1
  have hn : n * d = k * d + d := Nat.succ_mul k d
  let t : actualZariskiLinePowerSections O u (n * d) :=
    hn.symm ▸ actualZariskiLinePowerSections_mul O u a s
  have ht (i : ι) : t.val i = a.val i * s.val i := by
    exact coefficient_cast O u hn.symm (actualZariskiLinePowerSections_mul O u a s) i
  have hRes (i : ι) :
      res (vChart O u s i) (t.val i) =
        res (vChart O u s i) (s.val i) ^ n * res (vWhole O u s i) r := by
    rw [ht, map_mul, ha i]
    let u₀ := res (vChart O u s i) (s.val i)
    let r₀ := res (vWhole O u s i) r
    change (u₀ ^ k * r₀) * u₀ = u₀ ^ (k + 1) * r₀
    rw [pow_succ]
    ac_rfl
  have hChart (i : ι) : actualZariskiLinePowerSections_chartOpen O u t i ≤ V O u s i := by
    change X.basicOpen (t.val i) ≤ X.basicOpen (s.val i)
    rw [ht, X.basicOpen_mul]
    exact inf_le_right
  have hRead (i : ι) :
      V O u s i ⊓ actualZariskiLinePowerSections_chartOpen O u t i =
        V O u s i ⊓ X.basicOpen r := by
    change V O u s i ⊓ X.basicOpen (t.val i) = _
    have hi : IsUnit (res (vChart O u s i) (s.val i) ^ n) :=
      (X.toRingedSpace.isUnit_res_basicOpen (s.val i)).pow n
    rw [← X.basicOpen_res (f := t.val i) (homOfLE (vChart O u s i)).op, hRes,
      X.basicOpen_mul, X.basicOpen_of_isUnit hi,
      X.basicOpen_res (f := r) (homOfLE (vWhole O u s i)).op, ← inf_assoc, inf_idem]
  refine ⟨n, Nat.succ_pos k, Nat.mul_pos (Nat.succ_pos k) hd, t, ?_, hRes⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have h : x ∈ V O u s i ⊓ actualZariskiLinePowerSections_chartOpen O u t i :=
      ⟨hChart i hi, hi⟩
    rw [hRead i] at h
    exact h.2
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (X.basicOpen_le r hx)
    have h : x ∈ V O u s i ⊓ X.basicOpen r := ⟨hi, hx⟩
    rw [← hRead i] at h
    exact Opens.mem_iSup.mpr ⟨i, h.2⟩

end WP.AlgebraicGeometry.MarkedCurves
