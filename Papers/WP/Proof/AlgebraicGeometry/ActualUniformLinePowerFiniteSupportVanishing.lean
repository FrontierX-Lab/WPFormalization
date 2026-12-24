import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineOpenPowerMultiplication

/-! Products of actual framed line sections impose a prescribed finite set
of zeros in a degree controlled by the number of prescribed points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev Grade (d : ℕ) := actualZariskiLinePowerSections O u d
private abbrev NV {d : ℕ} := actualZariskiLinePowerSections_nonvanishing O u (d := d)
private abbrev chart {d : ℕ} (s : Grade O u d) (i : ι) :=
  actualZariskiLinePowerSections_chartOpen O u s i

/-- Actual multiplication meets the two actual nonvanishing opens. -/
theorem actualZariskiLinePowerSections_nonvanishing_mul
    (hu : ∀ i j, IsUnit (u i j)) {d e : ℕ} (s : Grade O u d) (t : Grade O u e) :
    NV O u (actualZariskiLineOpenPowerSection_mul O u s t) = NV O u s ⊓ NV O u t := by
  have hMul (i : ι) : chart O u (actualZariskiLineOpenPowerSection_mul O u s t) i =
      chart O u s i ⊓ chart O u t i := by
    change X.basicOpen (s.val i * t.val i) = X.basicOpen (s.val i) ⊓ X.basicOpen (t.val i)
    exact X.basicOpen_mul _ _
  apply le_antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have hm : x ∈ chart O u (actualZariskiLineOpenPowerSection_mul O u s t) i := hi
    rw [hMul] at hm
    exact ⟨Opens.mem_iSup.mpr ⟨i, hm.1⟩, Opens.mem_iSup.mpr ⟨i, hm.2⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx.1
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx.2
    have hOi : x ∈ O i := (X.basicOpen_le (s.val i)).trans inf_le_right hi
    have hOj : x ∈ O j := (X.basicOpen_le (t.val j)).trans inf_le_right hj
    have h : x ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓ chart O u t j :=
      ⟨⟨Opens.mem_top x, hOi, hOj⟩, hj⟩
    rw [← actualZariskiLinePowerSections_chartOpen_overlap O u t i j (hu i j)] at h
    refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    change x ∈ chart O u (actualZariskiLineOpenPowerSection_mul O u s t) i
    rw [hMul]
    exact ⟨hi, h.2⟩

/-- The product of one padding section and one fixed-degree section for each
prescribed point vanishes at the prescribed points and keeps their common open. -/
theorem exists_actualZariskiLinePowerSection_zeroAtFinitePoints_fixedDegree
    (hu : ∀ i j, IsUnit (u i j)) {d : ℕ} (G : X.Opens)
    (s : Grade O u d) (hs : G ≤ NV O u s) (n : ℕ)
    (x : Fin n → X) (h : ∀ i, ∃ t : Grade O u d, G ≤ NV O u t ∧ x i ∉ NV O u t) :
    ∃ t : Grade O u (d * (n + 1)), G ≤ NV O u t ∧ ∀ i, x i ∉ NV O u t := by
  induction n with
  | zero =>
    rw [show d * (0 + 1) = d from Nat.mul_one d]
    exact ⟨s, hs, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, ha, hax⟩ := ih (fun i => x i.castSucc) (fun i => h i.castSucc)
    obtain ⟨b, hb, hbx⟩ := h (Fin.last n)
    have he : d * (n + 1 + 1) = d * (n + 1) + d := Nat.mul_succ _ _
    rw [he]
    refine ⟨actualZariskiLineOpenPowerSection_mul O u a b, ?_, ?_⟩
    · rw [actualZariskiLinePowerSections_nonvanishing_mul O u hu]
      exact le_inf ha hb
    · intro i
      rw [actualZariskiLinePowerSections_nonvanishing_mul O u hu]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact fun hz => hbx hz.2
      · exact fun hz => hax j hz.1

end WP.AlgebraicGeometry.MarkedCurves
