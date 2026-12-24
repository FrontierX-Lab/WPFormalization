import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionPoleCancellation

/-! Nonvanishing and its lift on every residue fibre suffice to make the
actual generated comparison global, even when it contracts components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

/-- The chart cover tests whether the literal generated open is the whole scheme. -/
theorem actualZariskiLineSectionProj_generatedOpen_eq_top_iff :
    actualZariskiLineSectionProj_generatedOpen O u = ⊤ ↔
      actualZariskiLineSectionProj_hasPositiveCover O u := by
  unfold actualZariskiLineSectionProj_generatedOpen actualZariskiLineSectionProj_hasPositiveCover
  constructor
  · intro h x
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (h.symm ▸ Opens.mem_top x)
    exact ⟨a.1.1, a.1.2.property, a.1.2.val, a.2, ha⟩
  · intro h
    apply top_unique
    intro x _
    obtain ⟨d, hd, s, i, hi⟩ := h x
    exact Opens.mem_iSup.mpr ⟨(⟨d, ⟨s, hd⟩⟩, i), hi⟩

/-- A point of the original generated open has a nonvanishing positive
section in some degree above every prescribed bound. -/
theorem exists_actualZariskiLinePowerSections_nonvanishing_ge
    (h : actualZariskiLineSectionProj_hasPositiveCover O u) (x : X) (m : ℕ) :
    ∃ (d : ℕ) (_ : 0 < d) (_ : m ≤ d) (s : actualZariskiLinePowerSections O u d),
      x ∈ actualZariskiLinePowerSections_nonvanishing O u s := by
  obtain ⟨d, hd, s, i, hi⟩ := h x
  let t := actualZariskiLineSection_power O u (m + 1) s
  have ht : x ∈ actualZariskiLinePowerSections_chartOpen O u t i := by
    change x ∈ X.basicOpen (s.val i ^ (m + 1))
    rw [X.basicOpen_pow (s.val i) (Nat.succ_pos m)]
    exact hi
  have hm : m ≤ d * (m + 1) := by
    calc
      m ≤ m + 1 := Nat.le_succ m
      _ = 1 * (m + 1) := (one_mul _).symm
      _ ≤ d * (m + 1) := Nat.mul_le_mul_right _ hd
  exact ⟨d * (m + 1), Nat.mul_pos hd (Nat.succ_pos m), hm, t,
    Opens.mem_iSup.mpr ⟨i, ht⟩⟩

private theorem nonvanishing_cast {d e : ℕ} (h : d = e)
    (s : actualZariskiLinePowerSections O u d) :
    actualZariskiLinePowerSections_nonvanishing O u (h ▸ s : actualZariskiLinePowerSections O u e) =
      actualZariskiLinePowerSections_nonvanishing O u s := by
  cases h
  rfl

/-- A compact source whose actual positive sections generate is covered
by finitely many original sections of one common positive power. -/
theorem exists_actualZariskiLinePowerSections_finite_common_degree_cover [CompactSpace X]
    (h : actualZariskiLineSectionProj_hasPositiveCover O u) :
    ∃ (J : Type) (_ : Fintype J) (d : ℕ) (_ : 0 < d)
      (s : J → actualZariskiLinePowerSections O u d),
      (⨆ j, actualZariskiLinePowerSections_nonvanishing O u (s j)) = ⊤ := by
  classical
  choose d hd s i hi using h
  let V (x : X) := actualZariskiLinePowerSections_nonvanishing O u (s x)
  have hx (x : X) : x ∈ V x := Opens.mem_iSup.mpr ⟨i x, hi x⟩
  have hCover : (Set.univ : Set X) ⊆ ⋃ x : X, (V x : Set X) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (V x : Set X))
    (fun x => (V x).isOpen) hCover
  let D := ∏ j : ↥T, d j.val
  have hD : 0 < D := Finset.prod_pos (fun j _ => hd j.val)
  have hDiv (j : ↥T) : d j.val ∣ D := Finset.dvd_prod_of_mem (fun j : ↥T => d j.val)
    (Finset.mem_univ j)
  choose m hm using hDiv
  have hmPos (j : ↥T) : 0 < m j := by
    by_contra h
    have h0 := Nat.eq_zero_of_not_pos h
    exact hD.ne' ((hm j).trans (by rw [h0, mul_zero]))
  let t (j : ↥T) : actualZariskiLinePowerSections O u D :=
    (hm j).symm ▸ actualZariskiLineSection_power O u (m j) (s j.val)
  have ht (j : ↥T) : actualZariskiLinePowerSections_nonvanishing O u (t j) = V j.val := by
    dsimp only [t, V]
    rw [nonvanishing_cast O u]
    unfold actualZariskiLinePowerSections_nonvanishing
    apply congrArg iSup
    funext k
    change X.basicOpen ((s j.val).val k ^ m j) = X.basicOpen ((s j.val).val k)
    exact X.basicOpen_pow _ (hmPos j)
  refine ⟨↥T, inferInstance, D, hD, t, top_unique ?_⟩
  intro y hy
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨hjT, hjV⟩ := Set.mem_iUnion.mp hj
  exact Opens.mem_iSup.mpr ⟨⟨j, hjT⟩, (ht ⟨j, hjT⟩).symm ▸ hjV⟩

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

private abbrev fibreO (z : Spec (CommRingCat.of R)) (i : ι) := p.fiberι z ⁻¹ᵁ O i
private abbrev fibreU (z : Spec (CommRingCat.of R)) :=
  actualZariskiGluedLine_restrictTransition O u (p.fiberι z)
private abbrev fibrePower (z : Spec (CommRingCat.of R)) (d : ℕ) :=
  actualZariskiLinePowerSections (fibreO O p z) (fibreU O u p z) d
private abbrev fibreNonvanishing {z : Spec (CommRingCat.of R)} {d : ℕ}
    (s : fibrePower O u p z d) :=
  actualZariskiLinePowerSections_nonvanishing (fibreO O p z) (fibreU O u p z) s

/-- An actual positive cover on each residue fibre, with the required
nonvanishing opens lifted by original sections, covers the whole source. -/
theorem actualZariskiLineSectionProj_generatedOpen_eq_top_of_fibreNonvanishing
    (m : Spec (CommRingCat.of R) → ℕ)
    (hLift : ∀ z d, m z ≤ d → ∀ s : fibrePower O u p z d,
      ∃ a : actualZariskiLinePowerSections O u d,
        fibreNonvanishing O u p (actualZariskiLinePowerSections_pullback O u (p.fiberι z) d a) =
          fibreNonvanishing O u p s)
    (hGen : ∀ z (x : p.fiber z), ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d)
      (s : fibrePower O u p z d), x ∈ fibreNonvanishing O u p s) :
    actualZariskiLineSectionProj_generatedOpen O u = ⊤ := by
  apply (actualZariskiLineSectionProj_generatedOpen_eq_top_iff O u).mpr
  intro x
  have hx : x ∈ Set.range (p.fiberι (p x)) := by
    rw [p.range_fiberι]
    rfl
  obtain ⟨t, ht⟩ := hx
  obtain ⟨d, hd, hm, s, hs⟩ := hGen (p x) t
  obtain ⟨a, ha⟩ := hLift (p x) d hm s
  have h := actualZariskiLinePowerSections_nonvanishing_pullback O u (p.fiberι (p x)) a
  change fibreNonvanishing O u p
    (actualZariskiLinePowerSections_pullback O u (p.fiberι (p x)) d a) = _ at h
  have hx' : x ∈ actualZariskiLinePowerSections_nonvanishing O u a := by
    rw [← ht]
    exact (ha.symm.trans h).le hs
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
  exact ⟨d, hd, a, i, hi⟩

end WP.AlgebraicGeometry
