import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjNonvanishing
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! Clearing denominators on a finite original affine frame cover
of a nonvanishing open of the genuine homogeneous section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ}
  (s : actualZariskiLinePowerSections O u d)

private abbrev C (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev coeff (i : ι) : Γ(X, C O i) := s.val i
private abbrev D (i : ι) := actualZariskiLinePowerSections_chartOpen O u (d := d) s i
private abbrev W := actualZariskiLinePowerSections_nonvanishing O u (d := d) s
private abbrev ground (U : X.Opens) : CommRingCat := Γ(X, U)
private abbrev res {A B : X.Opens} (h : B ≤ A) : ground A →+* ground B :=
  (X.presheaf.map (homOfLE h).op).hom
private theorem d_le_c (i : ι) : D O u s i ≤ C O i := X.basicOpen_le (f := coeff O u s i)
private theorem d_le_w (i : ι) : D O u s i ≤ W O u s := le_iSup (D O u s) i

/-- A function on the genuine nonvanishing open can be represented in
each original affine frame with the very same finite denominator exponent. -/
theorem actualZariskiLineSectionProj_exists_uniform_denominator [Finite ι]
    (hAffine : ∀ i, IsAffineOpen (C O i)) (r : ground (W O u s)) :
    ∃ (n : ℕ) (a : ∀ i, ground (C O i)), ∀ i,
      res (d_le_c O u s i) (a i) =
        res (d_le_c O u s i) (coeff O u s i) ^ n * res (d_le_w O u s i) r := by
  have hLocal (i : ι) : ∃ (n : ℕ) (a : ground (C O i)),
      res (d_le_c O u s i) a =
        res (d_le_c O u s i) (coeff O u s i) ^ n * res (d_le_w O u s i) r :=
    exists_eq_pow_mul_of_isAffineOpen X (C O i) (hAffine i) (coeff O u s i)
      (res (d_le_w O u s i) r)
  choose n a ha using hLocal
  let := Fintype.ofFinite ι
  let N := Finset.univ.sup n
  refine ⟨N, fun i => coeff O u s i ^ (N - n i) * a i, ?_⟩
  intro i
  have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
  rw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private theorem res_comp {A B E : X.Opens} (h : B ≤ A) (k : E ≤ B) (a : ground A) :
    res k (res h a) = res (k.trans h) a := by
  change (X.presheaf.map (homOfLE k).op) ((X.presheaf.map (homOfLE h).op) a) =
    (X.presheaf.map (homOfLE (k.trans h)).op) a
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private abbrev J (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
private theorem j_le_l (i j : ι) : J O i j ≤ C O i := inf_le_inf_left _ inf_le_left
private theorem j_le_r (i j : ι) : J O i j ≤ C O j := inf_le_inf_left _ inf_le_right
private theorem j_le_u (i j : ι) : J O i j ≤ O i ⊓ O j := inf_le_right

/-- On each genuine affine overlap, an additional original coefficient
power annihilates the discrepancy between locally cleared numerators. -/
theorem actualZariskiLineSectionProj_clear_overlap (i j : ι)
    (hAffine : IsAffineOpen (J O i j)) (hu : IsUnit (u i j))
    (r : ground (W O u s)) (n : ℕ) (a : ground (C O i)) (b : ground (C O j))
    (ha : res (d_le_c O u s i) a =
      res (d_le_c O u s i) (coeff O u s i) ^ n * res (d_le_w O u s i) r)
    (hb : res (d_le_c O u s j) b =
      res (d_le_c O u s j) (coeff O u s j) ^ n * res (d_le_w O u s j) r) :
    ∃ m : ℕ, res (j_le_l O i j) (coeff O u s i) ^ m * res (j_le_l O i j) a =
      res (j_le_l O i j) (coeff O u s i) ^ m *
        (res (j_le_u O i j) (u i j) ^ (d * n) * res (j_le_r O i j) b) := by
  let f := res (j_le_l O i j) (coeff O u s i)
  let g := res (j_le_r O i j) (coeff O u s j)
  let c := res (j_le_u O i j) (u i j)
  let E := X.basicOpen (U := J O i j) f
  have hE₁ : E = J O i j ⊓ D O u s i := by
    exact X.basicOpen_res (f := coeff O u s i) (homOfLE (j_le_l O i j)).op
  have hE₂ : E = J O i j ⊓ D O u s j := hE₁.trans
    (actualZariskiLinePowerSections_chartOpen_overlap O u (d := d) s i j hu)
  let hE : E ≤ J O i j := X.basicOpen_le (f := f)
  let ei : E ≤ D O u s i := hE₁.le.trans inf_le_right
  let ej : E ≤ D O u s j := hE₂.le.trans inf_le_right
  have hf : f = c ^ d * g := by
    have h := s.property i j
    change f = res (j_le_u O i j) (u i j ^ d) * g at h
    simpa only [map_pow] using h
  have hA :
      res hE (res (j_le_l O i j) a) = res hE f ^ n * res (ei.trans (d_le_w O u s i)) r := by
    simpa only [f, map_mul, map_pow, res_comp] using congrArg (res ei) ha
  have hB :
      res hE (res (j_le_r O i j) b) = res hE g ^ n * res (ei.trans (d_le_w O u s i)) r := by
    simpa only [g, map_mul, map_pow, res_comp] using congrArg (res ej) hb
  have h : res hE (res (j_le_l O i j) a) =
      res hE (c ^ (d * n) * res (j_le_r O i j) b) := by
    rw [hA, map_mul, map_pow, hB, hf, map_mul, map_pow, mul_pow, pow_mul, mul_assoc]
  exact (hAffine.isLocalization_basicOpen f).exists_of_eq f h


/-- Clearing the finitely many genuine overlap discrepancies makes the
numerators into one actual global section of a power of the original line. -/
theorem actualZariskiLineSectionProj_exists_global_numerator [Finite ι]
    (hAffine : ∀ i, IsAffineOpen (C O i))
    (hOverlap : ∀ i j, IsAffineOpen (J O i j))
    (hu : ∀ i j, IsUnit (u i j)) (r : ground (W O u s)) :
    ∃ (k : ℕ) (a : actualZariskiLinePowerSections O u (k • d)), ∀ i,
      res (d_le_c O u s i) (a.val i) =
        res (d_le_c O u s i) (coeff O u s i) ^ k * res (d_le_w O u s i) r := by
  obtain ⟨n, a, ha⟩ := actualZariskiLineSectionProj_exists_uniform_denominator O u s hAffine r
  have hPairs (i j : ι) := actualZariskiLineSectionProj_clear_overlap O u s i j
    (hOverlap i j) (hu i j) r n (a i) (a j) (ha i) (ha j)
  choose m hm using hPairs
  let := Fintype.ofFinite ι
  let N : ℕ := Finset.univ.sup (fun ij : ι × ι => m ij.1 ij.2)
  refine ⟨N + n, ⟨fun i => coeff O u s i ^ N * a i, ?_⟩, ?_⟩
  · intro i j
    let f := res (j_le_l O i j) (coeff O u s i)
    let g := res (j_le_r O i j) (coeff O u s j)
    let c := res (j_le_u O i j) (u i j)
    have hf : f = c ^ d * g := by
      have h := s.property i j
      change f = res (j_le_u O i j) (u i j ^ d) * g at h
      simpa only [map_pow] using h
    have hle : m i j ≤ N :=
      Finset.le_sup (f := fun ij : ι × ι => m ij.1 ij.2) (Finset.mem_univ (i, j))
    have hN : f ^ N * res (j_le_l O i j) (a i) =
        f ^ N * (c ^ (d * n) * res (j_le_r O i j) (a j)) := by
      have h := congrArg (fun x => f ^ (N - m i j) * x) (hm i j)
      change f ^ (N - m i j) * (f ^ m i j * res (j_le_l O i j) (a i)) =
        f ^ (N - m i j) *
          (f ^ m i j * (c ^ (d * n) * res (j_le_r O i j) (a j))) at h
      simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle] using h
    change res (j_le_l O i j) (coeff O u s i ^ N * a i) =
      res (j_le_u O i j) (u i j ^ ((N + n) • d)) *
        res (j_le_r O i j) (coeff O u s j ^ N * a j)
    simp only [map_mul, map_pow]
    change f ^ N * res (j_le_l O i j) (a i) =
      c ^ ((N + n) • d) * (g ^ N * res (j_le_r O i j) (a j))
    rw [hN, hf, mul_pow, ← pow_mul, Nat.nsmul_eq_mul, add_mul, Nat.mul_comm N d,
      Nat.mul_comm n d, pow_add]
    ac_rfl
  · intro i
    change res (d_le_c O u s i) (coeff O u s i ^ N * a i) = _
    rw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add]

end WP.AlgebraicGeometry
