import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Polynomial.Basic

/-! Finite generation of the kernel of a surjective difference on
reciprocal polynomial charts over an arbitrary commutative ring. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open LaurentPolynomial

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {R V W J : Type} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [Module (LaurentPolynomial R) W]
  [IsScalarTower R (LaurentPolynomial R) W]

private def dir (b : Bool) (n : ℤ) : ℤ := if b then n else -n

private theorem dir_add (b : Bool) (m n : ℤ) : dir b (m + n) = dir b m + dir b n := by
  cases b
  · change -(m + n) = -m + -n
    omega
  · rfl

private theorem dir_dir (b : Bool) (n : ℤ) : dir b (dir b n) = n := by
  cases b <;> simp [dir]

private theorem finite_range_of_shift_vanishing {D : Type} [AddCommGroup D] [Module R D]
    [Module (LaurentPolynomial R) D] [IsScalarTower R (LaurentPolynomial R) D]
    [Module.Finite (LaurentPolynomial R) D] (σ : D →ₗ[R] V)
    (h : ∀ x : D, ∀ b, ∃ k : ℤ, ∀ n : ℤ, k ≤ n →
      σ ((T (dir b n) : LaurentPolynomial R) • x) = 0) :
    σ.range.FG := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := LaurentPolynomial R) (M := D)
  choose k hk using fun x : S => h x.val
  let lo : ℕ := S.attach.sup (fun x => (k x false).toNat)
  let hi : ℕ := S.attach.sup (fun x => (k x true).toNat)
  let l : ℤ := -(lo : ℤ)
  let u : ℤ := (hi : ℤ)
  let G := (S ×ˢ Finset.Icc l u).image
    (fun p => σ ((T p.2 : LaurentPolynomial R) • p.1))
  let A := Submodule.span R (G : Set V)
  have hPow (x : S) (n : ℤ) : σ ((T n : LaurentPolynomial R) • x.val) ∈ A := by
    by_cases hn : n < l
    · have hb : (k x false).toNat ≤ lo :=
        Finset.le_sup (f := fun x : S => (k x false).toNat) (Finset.mem_attach S x)
      have he := hk x false (-n) (by dsimp [l] at hn; omega)
      rw [show dir false (-n) = n by simp [dir]] at he
      rw [he]
      exact A.zero_mem
    by_cases hu : u < n
    · have hb : (k x true).toNat ≤ hi :=
        Finset.le_sup (f := fun x : S => (k x true).toNat) (Finset.mem_attach S x)
      have he := hk x true n (by dsimp [u] at hu; omega)
      rw [show dir true n = n from rfl] at he
      rw [he]
      exact A.zero_mem
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨(x.val, n),
      Finset.mem_product.mpr ⟨x.property, Finset.mem_Icc.mpr
        ⟨le_of_not_gt hn, le_of_not_gt hu⟩⟩, rfl⟩)
  have hScalar (x : S) (p : LaurentPolynomial R) : σ (p • x.val) ∈ A := by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, map_add]
      exact A.add_mem hp hq
    | C_mul_T n r =>
      rw [mul_smul, C_eq_algebraMap, IsScalarTower.algebraMap_smul, map_smul]
      exact A.smul_mem r (hPow x n)
  have he : A = σ.range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨_, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ Submodule.span (LaurentPolynomial R) (Set.range (fun s : S => s.val)) := by
        rw [show Set.range (fun s : S => s.val) = (S : Set D) from Subtype.range_coe, hS]
        exact Submodule.mem_top
      obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
      rw [Finsupp.sum, map_sum]
      exact A.sum_mem fun s _ => hScalar s _
  rw [← he]
  exact Submodule.fg_span G.finite_toSet

private def liftShifts (s : J → ℤ → V) : (J →₀ LaurentPolynomial R) →ₗ[R] V :=
  Finsupp.lsum R (fun i => (Finsupp.linearCombination R (s i)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap)

private theorem liftShifts_single (s : J → ℤ → V) (i : J) (a : R) (n : ℤ) :
    liftShifts s (Finsupp.single i (C a * T n)) = a • s i n := by
  rw [liftShifts, Finsupp.lsum_single, ← single_eq_C_mul_T]
  exact Finsupp.linearCombination_single R (v := s i) a n

private theorem liftShifts_comp (d : V →ₗ[R] W) (s : J → ℤ → V) (w : J → W)
    (h : ∀ i n, d (s i n) = (T n : LaurentPolynomial R) • w i) :
    d.comp (liftShifts s) =
      (Finsupp.linearCombination (LaurentPolynomial R) w).restrictScalars R := by
  apply Finsupp.lhom_ext
  intro i p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [Finsupp.single_add, map_add, map_add, hp, hq]
  | C_mul_T n r =>
    rw [LinearMap.comp_apply, liftShifts_single, map_smul, h, LinearMap.restrictScalars_apply,
      Finsupp.linearCombination_single, mul_smul, C_eq_algebraMap, IsScalarTower.algebraMap_smul]

variable {U : Type} [AddCommGroup U] [Module R U] [Module (Polynomial R) U]
  [IsScalarTower R (Polynomial R) U]

private def ChartTail (i : U →ₗ[R] V) (b : Bool) (s : ℤ → V) : Prop :=
  ∃ (k : ℤ) (x : U), ∀ n : ℕ, s (dir b (k + n)) = i ((Polynomial.X : Polynomial R) ^ n • x)

omit [IsScalarTower R (Polynomial R) U] in
private theorem ChartTail.add {i : U →ₗ[R] V} {b : Bool} {s t : ℤ → V}
    (hs : ChartTail i b s) (ht : ChartTail i b t) : ChartTail i b (fun n => s n + t n) := by
  obtain ⟨k, x, hx⟩ := hs
  obtain ⟨l, y, hy⟩ := ht
  let m := max k l
  let a := (m - k).toNat
  let c := (m - l).toNat
  refine ⟨m, (Polynomial.X : Polynomial R) ^ a • x +
    (Polynomial.X : Polynomial R) ^ c • y, ?_⟩
  intro n
  have hx' := hx (n + a)
  have hy' := hy (n + c)
  rw [show k + ((n + a : ℕ) : ℤ) = m + n by dsimp [a, m]; omega] at hx'
  rw [show l + ((n + c : ℕ) : ℤ) = m + n by dsimp [c, m]; omega] at hy'
  dsimp only
  rw [hx', hy', smul_add, map_add, pow_add, pow_add, mul_smul, mul_smul]

private theorem liftShifts_tail (i : U →ₗ[R] V) (b : Bool) (s : J → ℤ → V)
    (hs : ∀ j, ChartTail i b (s j)) (v : J →₀ LaurentPolynomial R) :
    ChartTail i b (fun n => liftShifts s ((T n : LaurentPolynomial R) • v)) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    exact ⟨0, 0, fun n => by simp⟩
  | add x y hx hy =>
    simp only [smul_add, map_add]
    exact hx.add hy
  | single j p =>
    induction p using LaurentPolynomial.induction_on' with
    | add x y hx hy =>
      simp only [Finsupp.single_add, smul_add, map_add]
      exact hx.add hy
    | C_mul_T z a =>
      obtain ⟨k, x, h⟩ := hs j
      refine ⟨k - dir b z, a • x, ?_⟩
      intro n
      have he : dir b (k - dir b z + n) + z = dir b (k + n) := by
        cases b <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] <;> omega
      dsimp only
      rw [Finsupp.smul_single, smul_eq_mul, mul_left_comm, ← T_add, he, liftShifts_single, h]
      rw [← (i.map_smul a), ← IsScalarTower.algebraMap_smul (Polynomial R) a,
        ← IsScalarTower.algebraMap_smul (Polynomial R) a, ← mul_smul, ← mul_smul, mul_comm]

omit [IsScalarTower R (Polynomial R) U] [Module (LaurentPolynomial R) W]
  [IsScalarTower R (LaurentPolynomial R) W] in
private theorem tail_vanishes (i : U →ₗ[R] V) (b : Bool) (d : V →ₗ[R] W)
    (hkill : ∀ x, d (i x) = 0 → ∃ n : ℕ, (Polynomial.X : Polynomial R) ^ n • x = 0)
    (s : ℤ → V) (hs : ChartTail i b s) (hzero : ∀ n, d (s n) = 0) :
    ∃ k : ℤ, ∀ n : ℤ, k ≤ n → s (dir b n) = 0 := by
  obtain ⟨k, x, hx⟩ := hs
  have hz := hzero (dir b (k + (0 : ℕ)))
  rw [hx 0, pow_zero, one_smul] at hz
  obtain ⟨m, hm⟩ := hkill x hz
  refine ⟨k + m, ?_⟩
  intro n hn
  let a := (n - (k + m)).toNat
  have h : k + ((a + m : ℕ) : ℤ) = n := by dsimp [a]; omega
  rw [← h, hx, pow_add, mul_smul, hm, smul_zero, map_zero]

section Charts

variable (B : Bool → Type) [∀ b, AddCommGroup (B b)] [∀ b, Module R (B b)]
  [∀ b, Module (Polynomial R) (B b)] [∀ b, IsScalarTower R (Polynomial R) (B b)]
  (i : ∀ b, B b →ₗ[R] V) (d : V →ₗ[R] W)

omit [IsScalarTower R (LaurentPolynomial R) W] [∀ b, IsScalarTower R (Polynomial R) (B b)] in
private theorem lifts_of_generator (hd : Function.Surjective d)
    (hshift : ∀ b x, d (i b ((Polynomial.X : Polynomial R) • x)) =
      (T (dir b 1) : LaurentPolynomial R) • d (i b x))
    (hclear : ∀ b y, ∃ (k : ℕ) (x : B b),
      d (i b x) = (T (dir b k) : LaurentPolynomial R) • y)
    (b : Bool) (x : B b) :
    ∃ s : ℤ → V, (∀ n, d (s n) = (T n : LaurentPolynomial R) • d (i b x)) ∧
      (∀ j, ChartTail (i j) j s) ∧
      ∀ n : ℕ, s (dir b n) = i b ((Polynomial.X : Polynomial R) ^ n • x) := by
  have hp (j : Bool) (y : B j) (n : ℕ) :
      d (i j ((Polynomial.X : Polynomial R) ^ n • y)) =
        (T (dir j n) : LaurentPolynomial R) • d (i j y) := by
    induction n with
    | zero => simp [dir]
    | succ n ih =>
      rw [pow_succ', mul_smul, hshift, ih, ← mul_smul, ← T_add,
        ← dir_add, Nat.cast_succ, add_comm (1 : ℤ)]
  obtain ⟨a, y, hy⟩ := hclear (!b) (d (i b x))
  let v : ℤ → V := fun n => (hd ((T n : LaurentPolynomial R) • d (i b x))).choose
  let s (n : ℤ) : V :=
    if 0 ≤ dir b n then i b ((Polynomial.X : Polynomial R) ^ (dir b n).toNat • x)
    else if (a : ℤ) ≤ dir (!b) n then
      i (!b) ((Polynomial.X : Polynomial R) ^ (dir (!b) n - a).toNat • y)
    else v n
  have hs (n : ℕ) : s (dir b n) = i b ((Polynomial.X : Polynomial R) ^ n • x) := by
    simp [s, dir_dir]
  refine ⟨s, ?_, ?_, hs⟩
  · intro n
    unfold s
    split
    · next h =>
        rw [hp, Int.toNat_of_nonneg h, dir_dir]
    · split
      · next h =>
          rw [hp, hy, ← mul_smul, ← T_add, ← dir_add, Int.toNat_of_nonneg (sub_nonneg.mpr h),
            sub_add_cancel, dir_dir]
      · exact (hd _).choose_spec
  · intro j
    by_cases he : j = b
    · subst j
      exact ⟨0, x, fun n => by rw [zero_add, hs]⟩
    have hj : j = !b := by cases j <;> cases b <;> first | rfl | exact (he rfl).elim
    subst j
    refine ⟨(a : ℤ) + 1, (Polynomial.X : Polynomial R) • y, ?_⟩
    intro n
    have hsign (k : ℤ) : dir b (dir (!b) k) = -k := by cases b <;> simp [dir]
    unfold s
    rw [hsign, ite_eq_right (by omega), dir_dir, ite_eq_left (by omega),
      show ((a : ℤ) + 1 + n - a).toNat = n + 1 by omega, pow_succ, mul_smul]

private theorem liftShifts_surjective
    (S : ∀ b, Finset (B b))
    (hS : ∀ b, Submodule.span (Polynomial R) (↑(S b) : Set (B b)) = ⊤)
    (s : (Σ b, ↥(S b)) → ℤ → V)
    (hs : ∀ b (x : S b) (n : ℕ), s ⟨b, x⟩ (dir b n) =
      i b ((Polynomial.X : Polynomial R) ^ n • x.val))
    (hpair : ∀ z, ∃ x y, z = i false x + i true y) :
    Function.Surjective (liftShifts (R := R) s) := by
  let A := (liftShifts (R := R) s).range
  have hMem (b : Bool) (x : S b) (p : Polynomial R) : i b (p • x.val) ∈ A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, map_add]
      exact A.add_mem hp hq
    | monomial n r =>
      refine ⟨Finsupp.single ⟨b, x⟩ (C r * T (dir b n)), ?_⟩
      rw [liftShifts_single, hs, ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul,
        ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul, (i b).map_smul r]
  have hA (b : Bool) (z : B b) : i b z ∈ A := by
    have hz : z ∈ Submodule.span (Polynomial R) (Set.range (fun x : S b => x.val)) := by
      rw [show Set.range (fun x : S b => x.val) = (↑(S b) : Set (B b)) from
        Subtype.range_coe, hS]
      exact Submodule.mem_top
    obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
    rw [Finsupp.sum, map_sum]
    exact A.sum_mem fun x _ => hMem b x _
  intro z
  obtain ⟨x, y, rfl⟩ := hpair z
  exact A.add_mem (hA false x) (hA true y)

private theorem finite_laurent_source (D I : Type) [CommRing D] [Finite I] :
    Module.Finite D (I →₀ D) := inferInstance

set_option maxHeartbeats 750000 in
-- Track both polynomial actions and the Laurent presentation on the same overlap.
/-- A surjective chart difference has finite kernel over the ground. Only the
overlap needs a finite presentation. The two polynomial modules may have torsion. -/
theorem actualLaurentChartDifference_kernel_finite
    [∀ b, Module.Finite (Polynomial R) (B b)] [Module.FinitePresentation (LaurentPolynomial R) W]
    (hd : Function.Surjective d) (hpair : ∀ z, ∃ x y, z = i false x + i true y)
    (hshift : ∀ b x, d (i b ((Polynomial.X : Polynomial R) • x)) =
      (T (if b then 1 else -1) : LaurentPolynomial R) • d (i b x))
    (hclear : ∀ b y, ∃ (k : ℕ) (x : B b),
      d (i b x) = (T (if b then (k : ℤ) else -(k : ℤ)) : LaurentPolynomial R) • y)
    (hkill : ∀ b x, d (i b x) = 0 → ∃ n : ℕ, (Polynomial.X : Polynomial R) ^ n • x = 0) :
    Module.Finite R d.ker := by
  classical
  choose S hS using fun b => Module.Finite.fg_top (R := Polynomial R) (M := B b)
  let J := Σ b, ↥(S b)
  let : Fintype J := by unfold J; infer_instance
  let : Module.Finite (LaurentPolynomial R) (J →₀ LaurentPolynomial R) :=
    finite_laurent_source _ J
  let w (a : J) := d (i a.1 a.2.val)
  choose s hs using fun a : J => lifts_of_generator B i d hd hshift hclear a.1 a.2.val
  let π := Finsupp.linearCombination (LaurentPolynomial R) w
  let σ := liftShifts (R := R) s
  have hσ : Function.Surjective σ :=
    liftShifts_surjective B i S hS s (fun b x => (hs ⟨b, x⟩).2.2) hpair
  have he : d.comp σ = π.restrictScalars R := liftShifts_comp d s w (fun a => (hs a).1)
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨y, rfl⟩ := hd x
    obtain ⟨v, rfl⟩ := hσ y
    exact ⟨v, (DFunLike.congr_fun he v).symm⟩
  let : Module.Finite (LaurentPolynomial R) π.ker :=
    Module.Finite.of_fg (Module.FinitePresentation.fg_ker π hπ)
  let g := σ.comp (π.ker.subtype.restrictScalars R)
  have hg (x : π.ker) : d (g x) = 0 := by
    change (d.comp σ) x.val = 0
    rw [he]
    exact x.property
  have hr : g.range = d.ker := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hg x
    · intro hy
      obtain ⟨v, rfl⟩ := hσ y
      have h : π v = 0 := (DFunLike.congr_fun he v).symm.trans hy
      exact ⟨⟨v, h⟩, rfl⟩
  apply Module.Finite.of_fg
  rw [← hr]
  apply finite_range_of_shift_vanishing g
  intro x b
  exact tail_vanishes (i b) b d (hkill b)
    (fun n => g ((T n : LaurentPolynomial R) • x))
    (liftShifts_tail (i b) b s (fun a => (hs a).2.1 b) x.val) (fun _ => hg _)

end Charts

end WP.AlgebraicGeometry.ProjectiveH1
