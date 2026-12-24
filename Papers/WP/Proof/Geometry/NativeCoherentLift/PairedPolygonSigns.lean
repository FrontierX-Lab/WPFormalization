import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.WP.Proof.Geometry.FinitePermutationQuotients

/-! The actual cyclic side pairing gives an even Euler integer directly
from its permutation, including all singleton vertex cycles. -/

noncomputable section
set_option autoImplicit false
open Equiv.Perm

namespace WP.V5.Stage1.CoherentLift

private def cycleClassEquiv {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Quotient (SameCycle.setoid σ) ≃
      Function.fixedPoints σ ⊕ {c : Equiv.Perm α // c ∈ σ.cycleFactorsFinset} := by
  classical
  let read (x : α) : Function.fixedPoints σ ⊕ {c : Equiv.Perm α // c ∈ σ.cycleFactorsFinset} :=
    if h : σ x = x then .inl ⟨x, h⟩
    else .inr ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩
  have hExact (x y : α) : read x = read y ↔ σ.SameCycle x y := by
    by_cases hx : σ x = x
    · by_cases hy : σ y = y
      · simp only [read, dite_eq_left hx, dite_eq_left hy, Sum.inl.injEq, Subtype.ext_iff]
        exact ⟨fun h => h ▸ SameCycle.rfl, fun h => h.eq_of_left hx⟩
      · simp only [read, dite_eq_left hx, dite_eq_right hy, reduceCtorEq, false_iff]
        exact fun h => hy (h.apply_eq_self_iff.mp hx)
    · by_cases hy : σ y = y
      · simp only [read, dite_eq_right hx, dite_eq_left hy, reduceCtorEq, false_iff]
        exact fun h => hx (h.apply_eq_self_iff.mpr hy)
      · simp only [read, dite_eq_right hx, dite_eq_right hy, Sum.inr.injEq, Subtype.ext_iff]
        exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx)
          (mem_support.mpr hy)).symm
  let descend : Quotient (SameCycle.setoid σ) →
      Function.fixedPoints σ ⊕ {c : Equiv.Perm α // c ∈ σ.cycleFactorsFinset} :=
    Quotient.lift read (fun x y h => (hExact x y).mpr h)
  apply Equiv.ofBijective descend
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound ((hExact x y).mp h)
  · rintro (x | c)
    · refine ⟨Quotient.mk _ x.val, ?_⟩
      change read x.val = _
      have hx : σ x.val = x.val := x.property
      simp only [read, dite_eq_left hx]
    · obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
      have he := (eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c.val c.property x).mpr hx
      have hs : x ∈ σ.support := (mem_support_iff_mem_support_of_mem_cycleFactorsFinset).mpr
        ⟨c.val, c.property, hx⟩
      refine ⟨Quotient.mk _ x, ?_⟩
      change read x = _
      simp only [read, dite_eq_right (mem_support.mp hs), Sum.inr.injEq, Subtype.ext_iff]
      exact he.symm

private theorem card_cycleClasses {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Nat.card (Quotient (SameCycle.setoid σ)) =
      Fintype.card (Function.fixedPoints σ) + σ.cycleType.card := by
  classical
  rw [Nat.card_congr (cycleClassEquiv σ), Nat.card_eq_fintype_card, Fintype.card_sum,
    cycleType_def, Multiset.card_map]
  congr 1
  exact Fintype.card_coe _

/-- A genuine closed polygon with `m` edge pairs has even Euler number.
The vertex count is the complete quotient by advancing across each glued
edge and then going to the next vertex in the original cyclic order. -/
theorem paired_polygon_vertex_edge_parity (m : ℕ) (hm : 0 < m)
    (τ : Equiv.Perm (Fin (2 * m))) (hτ : τ ^ 2 = 1) (hfree : ∀ i, τ i ≠ i) :
    Even (m + 1 + Nat.card (Quotient (SameCycle.setoid (finRotate (2 * m) * τ)))) := by
  let σ := finRotate (2 * m) * τ
  let V := Nat.card (Quotient (SameCycle.setoid σ))
  change Even (m + 1 + V)
  have hEmpty : IsEmpty (Function.fixedPoints τ) := ⟨fun x => hfree x.val x.property⟩
  have hτSign : sign τ = (-1 : ℤˣ) ^ m := by
    rw [sign_of_pow_two_eq_one hτ, Fintype.card_fin, Fintype.card_of_isEmpty,
      Nat.sub_zero, Nat.mul_comm 2 m, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hRotateSign : sign (finRotate (2 * m)) = (-1 : ℤˣ) := by
    rw [sign_finRotate, show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ,
      (even_two_mul (m - 1)).neg_one_pow, one_mul]
  have hσSign : sign σ = (-1 : ℤˣ) ^ (m + 1) := by
    change sign (finRotate (2 * m) * τ) = _
    rw [map_mul, hRotateSign, hτSign, pow_succ, mul_comm]
  have hCard := card_cycleClasses σ
  have hFix := card_fixedPoints σ
  rw [Fintype.card_fin] at hFix
  have hBound : σ.cycleType.sum ≤ 2 * m := by simpa only [Fintype.card_fin] using sum_cycleType_le σ
  have hCount : σ.cycleType.sum + σ.cycleType.card + 2 * Fintype.card (Function.fixedPoints σ) =
      2 * m + V := by dsimp only [V]; omega
  have hσSign' : sign σ = (-1 : ℤˣ) ^ V := by
    have he : (-1 : ℤˣ) ^ (2 * Fintype.card (Function.fixedPoints σ)) = 1 :=
      (even_two_mul _).neg_one_pow
    calc
      sign σ = (-1 : ℤˣ) ^ (σ.cycleType.sum + σ.cycleType.card) := sign_of_cycleType σ
      _ = (-1 : ℤˣ) ^ ((σ.cycleType.sum + σ.cycleType.card) +
          2 * Fintype.card (Function.fixedPoints σ)) := by
        rw [pow_add (-1 : ℤˣ) (σ.cycleType.sum + σ.cycleType.card), he, mul_one]
      _ = (-1 : ℤˣ) ^ (2 * m + V) := congrArg (fun n : ℕ => (-1 : ℤˣ) ^ n) hCount
      _ = (-1 : ℤˣ) ^ V := by rw [pow_add, (even_two_mul m).neg_one_pow, one_mul]
  have hPow : (-1 : ℤˣ) ^ (m + 1 + V) = 1 := by
    rw [pow_add, ← hσSign, hσSign', ← pow_add,
      ← two_mul, (even_two_mul V).neg_one_pow]
  apply (neg_one_pow_eq_one_iff_even (R := ℤˣ) ?_).mp hPow
  intro h
  have hx := congrArg (fun u : ℤˣ => (u : ℤ)) h
  norm_num at hx

#print axioms paired_polygon_vertex_edge_parity

end WP.V5.Stage1.CoherentLift

/-! The exact finite sign calculation after geometric half-angle transport
on an oriented paired polygon. Signs use the usual additive Z/2 values. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators
open Equiv.Perm WP.Geometry.FinitePermutationQuotients

namespace WP.V5.Stage1.CoherentLift

open Classical in
private theorem sum_by_quotient_fibers {α R : Type*} [Fintype α] [AddCommMonoid R]
    (r : Setoid α) (f : α → R) :
    (∑ i, f i) = ∑ q : Quotient r, ∑ i : {i : α // Quotient.mk r i = q}, f i.val := by
  classical
  have h := Equiv.sum_comp (Equiv.sigmaFiberEquiv (Quotient.mk r)) f
  rw [Fintype.sum_sigma] at h
  exact h.symm

open Classical in
private theorem sum_on_pair_fiber {α R : Type*} [Fintype α] [AddCommMonoid R]
    (τ : α → α) (ht : Function.Involutive τ) (hfree : ∀ x, τ x ≠ x)
    (f : α → R) (x : α) :
    (∑ i : {i : α // Quotient.mk (involutionSetoid τ ht) i = Quotient.mk (involutionSetoid τ ht) x},
      f i.val) = f x + f (τ x) := by
  classical
  let r := involutionSetoid τ ht
  let I := {i : α // Quotient.mk r i = Quotient.mk r x}
  let g : Bool → I := fun b => if b then ⟨τ x, Quotient.sound (Or.inr (ht x))⟩ else ⟨x, rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · intro b c h
      cases b <;> cases c <;> first | rfl | exfalso
      · exact hfree x (congrArg Subtype.val h).symm
      · exact hfree x (congrArg Subtype.val h)
    · intro i
      rcases (Quotient.exact i.property : i.val = x ∨ τ i.val = x) with h | h
      · exact ⟨false, Subtype.ext h.symm⟩
      · exact ⟨true, Subtype.ext ((congrArg τ h.symm).trans (ht i.val))⟩
  let e := Equiv.ofBijective g hg
  have he := Equiv.sum_comp e (fun i => f i.val)
  rw [← he]
  simp [e, g, add_comm]

open Classical in
/-- The product of the original vertex-cycle signs is positive once each
geometric opposite-side and boundary half-angle relation is established.
The sum ranges over the complete literal quotient of the cyclic pairing. -/
theorem paired_polygon_central_sign_parity (m : ℕ) (hm : 0 < m)
    (τ : Equiv.Perm (Fin (2 * m))) (hτ : τ ^ 2 = 1) (hfree : ∀ i, τ i ≠ i)
    (s ε : Fin (2 * m) → ZMod 2)
    (hPair : ∀ i, s i + s (τ i) = 1 + ε i + ε (τ i))
    (hBoundary : (∑ i, ε i) = 1) :
    let ν := finRotate (2 * m) * τ
    let r := SameCycle.setoid ν
    (∑ q : Quotient r, ((1 : ZMod 2) + (∑ i : {i : Fin (2 * m) // Quotient.mk r i = q}, s i.val))) = 0 := by
  classical
  dsimp only
  have ht : Function.Involutive τ := by
    intro i
    have h := congrArg (fun f : Equiv.Perm (Fin (2 * m)) => f i) hτ
    simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h
  let d (i : Fin (2 * m)) := s i - ε i
  let p := involutionSetoid τ ht
  have hdPairs (q : Quotient p) : (∑ i : {i // Quotient.mk p i = q}, d i.val) = 1 := by
    induction q using Quotient.inductionOn with
    | h i =>
      rw [sum_on_pair_fiber τ ht hfree d i]
      change s i - ε i + (s (τ i) - ε (τ i)) = 1
      calc
        _ = (s i + s (τ i)) - ε i - ε (τ i) := by abel
        _ = 1 := by rw [hPair i]; abel
  have hCard := card_eq_two_mul_involution_quotient τ ht hfree
  rw [Fintype.card_fin] at hCard
  have hCardPair : Nat.card (Quotient p) = m := by
    change 2 * m = 2 * Nat.card (Quotient p) at hCard
    omega
  have hDSum : (∑ i, d i) = (m : ZMod 2) := by
    rw [sum_by_quotient_fibers p d]
    simp_rw [hdPairs]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hCardPair, nsmul_one]
  have hSSum : (∑ i, s i) = (m : ZMod 2) + 1 := by
    have he : (∑ i, d i) = (∑ i, s i) - (∑ i, ε i) := by
      simp only [d, Finset.sum_sub_distrib]
    rw [hDSum, hBoundary] at he
    exact (sub_eq_iff_eq_add.mp he.symm)
  let r := SameCycle.setoid (finRotate (2 * m) * τ)
  change (∑ q : Quotient r, ((1 : ZMod 2) + (∑ i : {i : Fin (2 * m) // Quotient.mk r i = q}, s i.val))) = 0
  have hEven : Even (m + 1 + Nat.card (Quotient r)) := paired_polygon_vertex_edge_parity m hm τ hτ hfree
  have hZero : ((m + 1 + Nat.card (Quotient r) : ℕ) : ZMod 2) = 0 := by
    obtain ⟨k, hk⟩ := hEven
    rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_one, ← sum_by_quotient_fibers r, hSSum]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hZero
  exact (add_comm _ _).trans hZero

#print axioms paired_polygon_central_sign_parity

end WP.V5.Stage1.CoherentLift

/-! A global even discrepancy of vertex signs can be removed by paired
side sign flips. The paths are the actual finite original boundary walks. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators
open Set Equiv.Perm WP.Geometry.FinitePermutationQuotients

namespace WP.V5.Stage1.CoherentLift

variable {n : ℕ} (τ : Equiv.Perm (Fin n)) (hτ : Function.Involutive τ)

abbrev pairedPolygonVertexClasses := Quotient (SameCycle.setoid (finRotate n * τ))
abbrev pairedPolygonEdgeClasses := Quotient (involutionSetoid τ hτ)

local notation "V" => pairedPolygonVertexClasses τ
local notation "E" => pairedPolygonEdgeClasses τ hτ
local notation "ρ" => finRotate n
local notation "ν" => (ρ * τ)
local notation "v" => Quotient.mk (SameCycle.setoid ν)
local notation "e" => Quotient.mk (involutionSetoid τ hτ)

private theorem vertexClass_next_opposite (i : Fin n) : v (ρ (τ i)) = v i := by
  apply Quotient.sound
  exact (show (ν).SameCycle i (ν i) from SameCycle.rfl.apply_right).symm

include hτ in
private theorem vertexClass_opposite_eq_next (i : Fin n) : v (τ i) = v (ρ i) := by
  have h := vertexClass_next_opposite τ (τ i)
  rw [hτ i] at h
  exact h.symm

open Classical in
/-- Flipping an actual edge pair toggles both associated vertex factors. -/
def pairedPolygonEdgeIncidence (edge : E) (vertex : V) : ZMod 2 :=
  Quotient.lift (fun i => (if v i = vertex then 1 else 0) +
      (if v (ρ i) = vertex then 1 else 0))
    (by
      intro i j h
      change i = j ∨ τ i = j at h
      rcases h with rfl | rfl
      · rfl
      · rw [vertexClass_next_opposite τ i, vertexClass_opposite_eq_next τ hτ i, add_comm]) edge

local notation "incidence" => pairedPolygonEdgeIncidence τ hτ

private theorem two_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

open Classical in
private theorem sum_incidence_along_boundary (i : Fin n) (k : ℕ) (vertex : V) :
    (∑ j : Fin k, incidence (e ((ρ ^ j.val) i)) vertex) =
      (if v i = vertex then 1 else 0) + (if v ((ρ ^ k) i) = vertex then 1 else 0) := by
  induction k with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_apply, two_add_self]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin k, incidence (e ((ρ ^ j.val) i)) vertex) +
      incidence (e ((ρ ^ k) i)) vertex = _
    rw [ih, pow_succ', Equiv.Perm.mul_apply]
    change (if v i = vertex then 1 else 0) + (if v ((ρ ^ k) i) = vertex then 1 else 0) +
      ((if v ((ρ ^ k) i) = vertex then 1 else 0) + (if v (ρ ((ρ ^ k) i)) = vertex then 1 else 0)) = _
    rw [add_assoc, ← add_assoc (if v ((ρ ^ k) i) = vertex then (1 : ZMod 2) else 0),
      two_add_self, zero_add]

open Classical in
private theorem exists_incidence_boundary_pair (hn : 2 ≤ n) (base : Fin n) (q : V) :
    ∃ f : E → ZMod 2, ∀ vtx : V,
      (∑ edge, f edge * incidence edge vtx) =
        (if v base = vtx then 1 else 0) + (if q = vtx then 1 else 0) := by
  obtain ⟨i, rfl⟩ := Quotient.mk_surjective q
  have hSet : {x : Fin n | ρ x ≠ x} = univ := by
    apply eq_univ_of_forall
    intro x
    apply mem_support.mp
    rw [support_finRotate_of_le hn]
    exact Finset.mem_univ _
  have hCycle : (ρ).IsCycleOn (univ : Set (Fin n)) := by
    rw [← hSet]
    exact (isCycle_finRotate_of_le hn).isCycleOn
  obtain ⟨k, hk⟩ := (hCycle.2 (mem_univ base) (mem_univ i)).exists_nat_pow_eq
  refine ⟨fun edge => ∑ j : Fin k, if e ((ρ ^ j.val) base) = edge then 1 else 0, fun vtx => ?_⟩
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_incidence_along_boundary τ hτ base k vtx, hk]

open Classical in
/-- A zero total discrepancy has a genuine finite correction by unoriented
edge pairs. This uses only the exact consecutive boundary incidences. -/
theorem exists_pairedPolygon_edge_sign_correction (hn : 2 ≤ n) (base : Fin n)
    (b : V → ZMod 2) (hEven : (∑ q, b q) = 0) :
    ∃ f : E → ZMod 2, ∀ vtx : V, (∑ edge, f edge * incidence edge vtx) = b vtx := by
  choose path hPath using exists_incidence_boundary_pair τ hτ hn base
  refine ⟨fun edge => ∑ q, b q * path q edge, fun vtx => ?_⟩
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hPath, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hEven, zero_mul, zero_add]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

#print axioms exists_pairedPolygon_edge_sign_correction

end WP.V5.Stage1.CoherentLift

/-! An edge's sign correction changes exactly the bits of the original
vertex factors containing its two actual side incidences. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Equiv.Perm WP.Geometry.FinitePermutationQuotients
open scoped BigOperators

namespace WP.V5.Stage1.CoherentLift



variable {n : ℕ} (τ : Equiv.Perm (Fin n)) (hτ : Function.Involutive τ) (hfree : ∀ i, τ i ≠ i)
local notation "ρ" => finRotate n
local notation "ν" => (ρ * τ)
local notation "V" => pairedPolygonVertexClasses τ
local notation "E" => pairedPolygonEdgeClasses τ hτ
local notation "e" => Quotient.mk (involutionSetoid τ hτ)
local notation "v" => Quotient.mk (SameCycle.setoid ν)

include hτ in
private theorem pairedPolygon_vertex_class_opposite (i : Fin n) : v (τ i) = v (ρ i) := by
  apply Quotient.sound
  show (ν).SameCycle (τ i) (ρ i)
  have he : ν (τ i) = ρ i := by change ρ (τ (τ i)) = ρ i; rw [hτ i]
  rw [← he]
  exact (show (ν).SameCycle (τ i) (τ i) from SameCycle.rfl).apply_right

include hfree in
open Classical in
/-- The sum of edge flips over a true cyclic vertex fiber is exactly the
incidence sum from the actual two-sided edge pairs. -/
theorem pairedPolygon_vertex_fiber_edge_flip_sum (f : E → ZMod 2) (q : V) :
    (∑ i : {i : Fin n // v i = q}, f (e i.val)) =
      ∑ edge, f edge * pairedPolygonEdgeIncidence τ hτ edge q := by
  classical
  let g (i : Fin n) := if v i = q then f (e i) else (0 : ZMod 2)
  have hg : (∑ i : {i : Fin n // v i = q}, f (e i.val)) = ∑ i, g i := by
    have h := Finset.sum_subtype (p := fun i : Fin n => v i = q) (F := inferInstance)
      (Finset.univ.filter fun i : Fin n => v i = q)
      (fun i => by simp) (fun i => f (e i))
    rw [← h, Finset.sum_filter]
  rw [hg, sum_by_quotient_fibers (involutionSetoid τ hτ)]
  apply Finset.sum_congr rfl
  intro edge _
  induction edge using Quotient.inductionOn with
  | h i =>
    rw [sum_on_pair_fiber τ hτ hfree g i]
    have he : e (τ i) = e i := Quotient.sound (Or.inr (hτ i))
    change ((if v i = q then f (e i) else 0) + (if v (τ i) = q then f (e (τ i)) else 0)) =
      f (e i) * ((if v i = q then 1 else 0) + (if v (ρ i) = q then 1 else 0))
    rw [he, pairedPolygon_vertex_class_opposite τ hτ i, mul_add]
    simp only [mul_ite, mul_one, mul_zero]

include hfree in
open Classical in
/-- Correct all true vertex-cycle sign bits simultaneously, using only
one real sign choice for each pair of opposite original sides. -/
theorem exists_pairedPolygon_side_flip_kills_vertex_bits (hn : 2 ≤ n) (base : Fin n) (s : Fin n → ZMod 2)
    (hGlob : (∑ q : V, (1 + ∑ i : {i : Fin n // v i = q}, s i.val)) = 0) :
    ∃ f : E → ZMod 2, ∀ q : V, 1 + (∑ i : {i : Fin n // v i = q}, (s i.val + f (e i.val))) = 0 := by
  let b (q : V) := 1 + ∑ i : {i : Fin n // v i = q}, s i.val
  obtain ⟨f, hf⟩ := exists_pairedPolygon_edge_sign_correction τ hτ hn base b hGlob
  refine ⟨f, fun q => ?_⟩
  rw [Finset.sum_add_distrib, ← add_assoc, pairedPolygon_vertex_fiber_edge_flip_sum τ hτ hfree f q, hf]
  change b q + b q = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

include hτ hfree in
open Classical in
/-- The total discrepancy vanishes directly on the original finite side
type, deriving its even cardinality from the actual pairing. -/
theorem paired_polygon_central_sign_parity_of_involutive (hn : 2 ≤ n)
    (s ε : Fin n → ZMod 2)
    (hPair : ∀ i, s i + s (τ i) = 1 + ε i + ε (τ i)) (hBoundary : (∑ i, ε i) = 1) :
    (∑ q : V, (1 + ∑ i : {i : Fin n // v i = q}, s i.val)) = 0 := by
  classical
  let m := Nat.card E
  have hCard : n = 2 * m := by
    simpa only [Fintype.card_fin] using card_eq_two_mul_involution_quotient τ hτ hfree
  have hm : 0 < m := by omega
  have hPow : τ^2 = 1 := by
    ext i
    change (τ (τ i)).val = i.val
    exact congrArg Fin.val (hτ i)
  have hGen (N : ℕ) (hN : N = 2*m) (σ : Equiv.Perm (Fin N)) (hInv : σ^2=1)
      (hFree : ∀ i, σ i ≠ i) (s' ε' : Fin N → ZMod 2)
      (hP : ∀ i, s' i + s' (σ i) = 1 + ε' i + ε' (σ i)) (hB : (∑ i, ε' i) = 1) :
      let V' := SameCycle.setoid (finRotate N * σ)
      (∑ q : Quotient V', (1 + ∑ i : {i : Fin N // Quotient.mk V' i = q}, s' i.val)) = 0 := by
    subst N
    exact paired_polygon_central_sign_parity m hm σ hInv hFree s' ε' hP hB
  exact hGen n hCard τ hPow hfree s ε hPair hBoundary

#print axioms pairedPolygon_vertex_fiber_edge_flip_sum
#print axioms exists_pairedPolygon_side_flip_kills_vertex_bits
#print axioms paired_polygon_central_sign_parity_of_involutive

end WP.V5.Stage1.CoherentLift

/-! The endpoint comparison of two opposite half-angle transports gives the
literal pair sign, and the sign quotient identifies it with Z/2. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP.V5.Stage1.CoherentLift

/-- Comparison at the two endpoints of a reversed paired chord, in the
convention that the incoming root is the reverse root divided by `I`. -/
theorem opposite_side_half_sign_relation
    (J₀ J₁ J' U U' B B' s s' ε ε' : ℂ)
    (hB' : B' ≠ 0) (hU' : U' ≠ 0) (hε' : ε' ≠ 0) (hs' : (s')^2 = 1)
    (hStart : J₀ * U = s * B') (hOpposite : J' * U' = s' * B) (hInverse : J₁ * J' = 1)
    (hRatio : (J₀ * U) / (Complex.I * (ε' * (B' / Complex.I))) =
      (J₁ * (ε * (B / Complex.I))) / (Complex.I * U')) :
    s * s' = -(ε * ε') := by
  have hB : J₁ * B = s' * U' := by
    have he : s' * (J₁ * B) = U' := by
      calc
        _ = J₁ * (s' * B) := by ac_rfl
        _ = J₁ * (J' * U') := by rw [← hOpposite]
        _ = U' := by rw [← mul_assoc, hInverse, one_mul]
    calc
      _ = s' * (s' * (J₁ * B)) := by rw [← mul_assoc, ← pow_two, hs', one_mul]
      _ = _ := by rw [he]
  have hLeft : (J₀ * U) / (Complex.I * (ε' * (B' / Complex.I))) = s / ε' := by
    rw [hStart]
    field_simp [hB', hε', Complex.I_ne_zero]
  have hRight : (J₁ * (ε * (B / Complex.I))) / (Complex.I * U') = -ε * s' := by
    calc
      _ = ε * (J₁ * B) / (Complex.I ^ 2 * U') := by
        field_simp [Complex.I_ne_zero, hU']
      _ = _ := by rw [hB, Complex.I_sq]; field_simp [hU']
  rw [hLeft, hRight] at hRatio
  have h := (div_eq_iff hε').mp hRatio
  calc
    s * s' = ((-ε * s') * ε') * s' := by rw [h]
    _ = -(ε * ε') * (s')^2 := by ring
    _ = _ := by rw [hs', mul_one]

open Classical in
/-- The additive central bit of an actual complex phase known to be `±1`. -/
def complexPhaseSignBit (x : ℂ) : ZMod 2 := if x = 1 then 0 else 1

@[simp] theorem complexPhaseSignBit_one : complexPhaseSignBit 1 = 0 := by simp [complexPhaseSignBit]

@[simp] theorem complexPhaseSignBit_neg_one : complexPhaseSignBit (-1) = 1 := by
  simp [complexPhaseSignBit, show (-1 : ℂ) ≠ 1 by norm_num]

@[simp] theorem complexPhaseSignBit_eq_zero {x : ℂ} : complexPhaseSignBit x = 0 ↔ x = 1 := by
  classical
  by_cases h : x = 1
  · simp [h]
  · simp [complexPhaseSignBit, h, show (1 : ZMod 2) ≠ 0 by decide]

theorem complexPhaseSignBit_mul {x y : ℂ} (hx : x^2 = 1) (hy : y^2 = 1) :
    complexPhaseSignBit (x*y) = complexPhaseSignBit x + complexPhaseSignBit y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (one_pow 2).symm) with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans (one_pow 2).symm) with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem complexPhaseSignBit_neg {x : ℂ} (hx : x^2 = 1) :
    complexPhaseSignBit (-x) = 1 + complexPhaseSignBit x := by
  rw [← neg_one_mul, complexPhaseSignBit_mul (by norm_num) hx, complexPhaseSignBit_neg_one]

open scoped BigOperators in
theorem complexPhaseSignBit_prod {α : Type*} (T : Finset α) (f : α → ℂ)
    (hf : ∀ i ∈ T, (f i)^2 = 1) :
    complexPhaseSignBit (∏ i ∈ T, f i) = ∑ i ∈ T, complexPhaseSignBit (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hT (j : α) (hj : j ∈ T) := hf j (Finset.mem_insert_of_mem hj)
    have hsq : (∏ j ∈ T, f j)^2 = 1 := by
      rw [← Finset.prod_pow]
      apply Finset.prod_eq_one
      exact hT
    rw [Finset.prod_insert hi, Finset.sum_insert hi, complexPhaseSignBit_mul (hf i (Finset.mem_insert_self _ _)) hsq, ih hT]

#print axioms opposite_side_half_sign_relation
#print axioms complexPhaseSignBit_prod

end WP.V5.Stage1.CoherentLift

/-! Ordered finite products along a genuine cyclic vertex permutation. -/

set_option autoImplicit false

namespace WP.V5.Stage1.CoherentLift

/-- Multiply the original successive labels on the left, the order in
which they act on the original starting point. -/
def vertexOrderedWord {n : ℕ} {G : Type*} [Monoid G] (σ : Equiv.Perm (Fin n))
    (a : Fin n → G) (i : Fin n) (k : ℕ) : G :=
  @Nat.rec (fun _ => G) 1 (fun j p => a ((σ ^ j) i) * p) k

@[simp] theorem vertexOrderedWord_zero {n : ℕ} {G : Type*} [Monoid G]
    (σ : Equiv.Perm (Fin n)) (a : Fin n → G) (i : Fin n) : vertexOrderedWord σ a i 0 = 1 := rfl

theorem vertexOrderedWord_succ {n : ℕ} {G : Type*} [Monoid G]
    (σ : Equiv.Perm (Fin n)) (a : Fin n → G) (i : Fin n) (k : ℕ) :
    vertexOrderedWord σ a i (k+1) = a ((σ ^ k) i) * vertexOrderedWord σ a i k := rfl

theorem vertexOrderedWord_map {n : ℕ} {G H : Type*} [Monoid G] [Monoid H] (f : G →* H)
    (σ : Equiv.Perm (Fin n)) (a : Fin n → G) (i : Fin n) (k : ℕ) :
    f (vertexOrderedWord σ a i k) = vertexOrderedWord σ (fun j => f (a j)) i k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [vertexOrderedWord_succ, map_mul, ih]

end WP.V5.Stage1.CoherentLift
