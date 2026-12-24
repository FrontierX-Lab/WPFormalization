import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

/-! A uniform polynomial degree bound for matching sections on reciprocal affine charts. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {R M N W : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module R[X] M]
  [IsScalarTower R R[X] M]

private def polynomialClosure (U : Submodule R M)
    (h : ∀ x ∈ U, (X : R[X]) • x ∈ U) : Submodule R[X] M where
  carrier := U
  zero_mem' := U.zero_mem
  add_mem' := U.add_mem
  smul_mem' p x hx := by
    change p • x ∈ U
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
      exact U.smul_mem _ hx
    | add p q hp hq =>
      rw [add_smul]
      exact U.add_mem hp hq
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ (X : R[X]), mul_smul]
      exact h _ ih

private def chartCoordinate (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] [Module R[X] M] [IsScalarTower R R[X] M] : M →ₗ[R] M :=
  (LinearMap.lsmul R[X] M X).restrictScalars R

private def chartWindow (B : Submodule R M) : ℕ → Submodule R M
  | 0 => B
  | n + 1 => B ⊔ (chartWindow B n).map (chartCoordinate R M)

private theorem chartWindow_mono (B : Submodule R M) : Monotone (chartWindow B) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact le_sup_left
  | succ n ih => exact sup_le_sup le_rfl (Submodule.map_mono ih)

private theorem chartWindow_pow (B : Submodule R M) {x : M} {k : ℕ}
    (h : x ∈ chartWindow B k) (n : ℕ) :
    (X : R[X]) ^ n • x ∈ chartWindow B (k + n) := by
  induction n with
  | zero => simpa only [pow_zero, one_smul, Nat.add_zero] using h
  | succ n ih =>
    rw [pow_succ', mul_smul, Nat.add_succ, chartWindow]
    exact (show (chartWindow B (k + n)).map (chartCoordinate R M) ≤ _ from
      le_sup_right) ⟨_, ih, rfl⟩

private theorem chartWindow_total (s : Finset M)
    (hs : Submodule.span R[X] (s : Set M) = ⊤) (x : M) :
    ∃ n, x ∈ chartWindow (Submodule.span R (s : Set M)) n := by
  let B := Submodule.span R (s : Set M)
  let U := ⨆ n, chartWindow B n
  have hU : ∀ z ∈ U, (X : R[X]) • z ∈ U := by
    intro z hz
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
      (chartWindow_mono B).directed_le).mp hz
    exact (le_iSup (chartWindow B) (n + 1))
      (by simpa only [pow_one] using chartWindow_pow B hn 1)
  have htop : (⊤ : Submodule R[X] M) ≤ polynomialClosure U hU := by
    rw [← hs, Submodule.span_le]
    exact fun _ hy => (le_iSup (chartWindow B) 0) (Submodule.subset_span hy)
  exact (Submodule.mem_iSup_of_directed _ (chartWindow_mono B).directed_le).mp
    (htop (show x ∈ (⊤ : Submodule R[X] M) from trivial) : x ∈ U)

private theorem uniformWindow {S A : Type} [CommRing S] [AddCommGroup A] [Module S A]
    (F : ℕ → Submodule S A) (h : Monotone F) (hF : ∀ x, ∃ n, x ∈ F n)
    {K : Submodule S A} (hK : K.FG) : ∃ n, K ≤ F n := by
  obtain ⟨s, rfl⟩ := hK
  choose bound hb using hF
  refine ⟨s.sup bound, Submodule.span_le.mpr ?_⟩
  intro x hx
  exact h (Finset.le_sup (f := bound) (show x ∈ s from hx)) (hb x)

private theorem chartCoordinate_ker_fg [IsNoetherianRing R] [Module.Finite R[X] M] :
    (LinearMap.ker (chartCoordinate R M)).FG := by
  let T := LinearMap.lsmul R[X] M X
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.ker T)
  let U := Submodule.span R (s : Set M)
  have hU : U ≤ LinearMap.ker (chartCoordinate R M) := by
    refine Submodule.span_le.mpr fun x hx => ?_
    change x ∈ LinearMap.ker T
    rw [← hs]
    exact Submodule.subset_span hx
  have hX : ∀ x ∈ U, (X : R[X]) • x ∈ U := by
    intro x hx
    change chartCoordinate R M x ∈ U
    rw [LinearMap.mem_ker.mp (hU hx)]
    exact U.zero_mem
  have h : LinearMap.ker T ≤ polynomialClosure U hX := by
    rw [← hs, Submodule.span_le]
    exact fun _ hx => Submodule.subset_span hx
  exact ⟨s, le_antisymm hU h⟩

private theorem chartWindow_descent [IsNoetherianRing R] [Module.Finite R[X] M]
    (s : Finset M) (hs : Submodule.span R[X] (s : Set M) = ⊤) :
    let B := Submodule.span R (s : Set M)
    ∃ c : ℕ, ∀ k n : ℕ, c ≤ k → ∀ x : M,
      (X : R[X]) ^ n • x ∈ chartWindow B (k + n) → x ∈ chartWindow B k := by
  let B := Submodule.span R (s : Set M)
  let T := chartCoordinate R M
  have hB : B.FG := ⟨s, rfl⟩
  have hb : (B.comap T).FG :=
    Submodule.fg_of_fg_map_of_fg_inf_ker T
      (hB.of_le (Submodule.map_comap_le _ _))
      ((chartCoordinate_ker_fg (R := R) (M := M)).of_le inf_le_right)
  obtain ⟨c, hc⟩ := uniformWindow (chartWindow B) (chartWindow_mono B)
    (chartWindow_total s hs) hb
  refine ⟨c, fun k n hk x => ?_⟩
  induction n with
  | zero =>
    rw [pow_zero, one_smul, Nat.add_zero]
    exact id
  | succ n ih =>
    intro hx
    rw [pow_succ', mul_smul, Nat.add_succ, chartWindow] at hx
    obtain ⟨b, hb, _, ⟨y, hy, rfl⟩, he⟩ := Submodule.mem_sup.mp hx
    have hz : (X : R[X]) ^ n • x - y ∈ B.comap T := by
      change T _ ∈ B
      rw [map_sub, show T ((X : R[X]) ^ n • x) = b + T y from he.symm,
        add_sub_cancel_right]
      exact hb
    apply ih
    have h := chartWindow_mono B (hk.trans (Nat.le_add_right k n)) (hc hz)
    simpa only [sub_add_cancel] using (chartWindow B (k + n)).add_mem h hy

variable [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
  [AddCommGroup W] [Module R[X] W]

private def clearedSections (B : Submodule R M) (f : M →ₗ[R[X]] W) (g : N →+ W)
    (hC : ∀ (r : R) (y : N), g (r • y) = C r • g y) (c : ℕ) : Submodule R N where
  carrier := {y | ∃ (n : ℕ) (x : M), x ∈ chartWindow B (c + n) ∧
    (X : R[X]) ^ n • g y = f x}
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨m, a, ha, ea⟩ ⟨n, b, hb, eb⟩
    refine ⟨m + n, (X : R[X]) ^ n • a + (X : R[X]) ^ m • b,
      (chartWindow B _).add_mem ?_ ?_, ?_⟩
    · rw [← Nat.add_assoc]
      exact chartWindow_pow B ha n
    · rw [Nat.add_comm m n, ← Nat.add_assoc]
      exact chartWindow_pow B hb m
    · rw [map_add, smul_add, pow_add, mul_smul, mul_smul,
        smul_comm _ _ (g y), ea, eb, map_add, map_smul, map_smul]
  smul_mem' := by
    rintro r y ⟨n, a, ha, ea⟩
    refine ⟨n, r • a, (chartWindow B _).smul_mem r ha, ?_⟩
    rw [hC, smul_comm, ea, ← map_smul, ← Polynomial.algebraMap_eq,
      IsScalarTower.algebraMap_smul]

/-- On two reciprocal polynomial charts, the first coordinates of all matching
pairs lie in a single finite ground module. The overlap may have torsion. -/
theorem actualPolynomialChart_matching_fg_bound [IsNoetherianRing R]
    [Module.Finite R[X] M] [Module.Finite R[X] N]
    (f : M →ₗ[R[X]] W) [IsLocalizedModule.Away X f] (g : N →+ W)
    (hC : ∀ (r : R) (y : N), g (r • y) = C r • g y)
    (hX : ∀ y : N, (X : R[X]) • g ((X : R[X]) • y) = g y) :
    ∃ U : Submodule R M, U.FG ∧ ∀ x y, f x = g y → x ∈ U := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R[X] M).FG)
  let B := Submodule.span R (s : Set M)
  let D (k : ℕ) := clearedSections B f g hC k
  have hD (k : ℕ) (y : N) (hy : y ∈ D k) : (X : R[X]) • y ∈ D k := by
    obtain ⟨n, a, ha, ea⟩ := hy
    refine ⟨n + 1, a, chartWindow_mono B (Nat.le_succ _) ha, ?_⟩
    rw [pow_succ, mul_smul, hX, ea]
  let Q (k : ℕ) := polynomialClosure (D k) (hD k)
  have mono : Monotone Q := by
    rintro i j hij _ ⟨n, a, ha, ea⟩
    exact ⟨n, a, chartWindow_mono B (Nat.add_le_add_right hij n) ha, ea⟩
  have total (y : N) : ∃ k, y ∈ Q k := by
    obtain ⟨n, a, ha⟩ := IsLocalizedModule.Away.surj f (X : R[X]) (g y)
    obtain ⟨k, hk⟩ := chartWindow_total s hs a
    exact ⟨k, n, a, chartWindow_mono B (Nat.le_add_right _ _) hk, ha⟩
  obtain ⟨k, hk⟩ := uniformWindow Q mono total Module.Finite.fg_top
  obtain ⟨c, hc⟩ := chartWindow_descent s hs
  have fg (n : ℕ) : (chartWindow B n).FG := by
    induction n with
    | zero => exact ⟨s, rfl⟩
    | succ n ih =>
      rw [chartWindow]
      exact (show B.FG from ⟨s, rfl⟩).sup (ih.map _)
  refine ⟨_, fg (max c k), ?_⟩
  intro x y he
  obtain ⟨n, a, ha, ea⟩ := hk (show y ∈ (⊤ : Submodule R[X] N) from trivial)
  have heq : f ((X : R[X]) ^ n • x) = f a := by rw [map_smul, he, ea]
  obtain ⟨l, hl⟩ := IsLocalizedModule.Away.exists_of_eq (X : R[X]) heq
  apply hc _ (n + l) (le_max_left _ _)
  rw [Nat.add_comm n l, pow_add, mul_smul, hl, Nat.add_comm l n, ← Nat.add_assoc]
  exact chartWindow_mono B (Nat.add_le_add_right (Nat.add_le_add_right
    (le_max_right _ _) _) _) (chartWindow_pow B ha l)

end WP.AlgebraicGeometry.ProjectiveH1
