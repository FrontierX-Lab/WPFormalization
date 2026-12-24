import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Group
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletCornerAngles
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletCyclicBoundary
import Papers.WP.Proof.Geometry.NativeCoherentLift.PairedPolygonSigns

/-! Correct the actual linear side representatives on opposite pairs so
that every true vertex word has the identity central sign. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open Set Metric Topology Equiv.Perm
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.FinitePermutationQuotients

/-- Enumerate the literal same-cycle fiber by powers of the original
permutation from the chosen original vertex. -/
def vertexCycle_iterates_equiv {n : ℕ} (ν : Equiv.Perm (Fin n)) (i : Fin n) :
    Fin (orderOf (Equiv.Perm.cycleOf ν i)) ≃
      {j : Fin n // Quotient.mk (SameCycle.setoid ν) j = Quotient.mk (SameCycle.setoid ν) i} := by
  classical
  let k := orderOf (Equiv.Perm.cycleOf ν i)
  have hk : 0 < k := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  let m (j : Fin k) : {j : Fin n // Quotient.mk (SameCycle.setoid ν) j = Quotient.mk (SameCycle.setoid ν) i} :=
    ⟨(ν ^ j.val) i, Quotient.sound ((show ν.SameCycle i i from SameCycle.rfl).pow_right).symm⟩
  apply Equiv.ofBijective m
  refine ⟨fun j l h => permutation_cycle_iterates_injective ν i (congrArg Subtype.val h), ?_⟩
  intro j
  have he : ν.SameCycle j.val i := Quotient.exact j.property
  obtain ⟨r, hr⟩ := he.symm.exists_nat_pow_eq
  refine ⟨⟨r % k, Nat.mod_lt _ hk⟩, Subtype.ext ?_⟩
  change (ν ^ (r % k)) i = j.val
  calc
    _ = ((Equiv.Perm.cycleOf ν i) ^ (r % k)) i := (Equiv.Perm.cycleOf_pow_apply_self ν i _).symm
    _ = ((Equiv.Perm.cycleOf ν i) ^ r) i := by rw [pow_mod_orderOf]
    _ = _ := (Equiv.Perm.cycleOf_pow_apply_self ν i _).trans hr

private theorem projective_class_neg_eq (A : SL(2, ℝ)) :
    (QuotientGroup.mk (-A) : PSL2) = QuotientGroup.mk A := by
  let q := QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))
  have hC : (-1 : SL(2, ℝ)) ∈ Subgroup.center (SL(2, ℝ)) := by
    apply Subgroup.mem_center_iff.mpr
    intro B
    simp only [neg_mul, mul_neg, one_mul, mul_one]
  have hQ : q (-1 : SL(2, ℝ)) = 1 := (QuotientGroup.eq_one_iff _).mpr hC
  change q (-A) = q A
  rw [← neg_one_mul, map_mul, hQ, one_mul]

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "ν" => nativeDirichletVertexCycle hTF F hModel hCompact hCenter

/-- The same original paired polygon has inverse-compatible linear side
representatives whose actual vertex relations are all identities. The
input sign identities are the real half-angle transport around its sides. -/
theorem exists_nativeDirichlet_corrected_linear_side_representatives
    (L : Fin N → SL(2, ℝ)) (hL : ∀ i, (QuotientGroup.mk (L i) : PSL2) = ((a i)⁻¹ : Γ).val)
    (hInverse : ∀ i, L (τ i) = (L i)⁻¹)
    (U s ε : Fin N → ℂ) (hU : ∀ i, U i ≠ 0) (hs : ∀ i, (s i)^2 = 1) (hε : ∀ i, (ε i)^2 = 1)
    (hCorner : ∀ i, realMobiusHalfPhase (L i) (v i) * U i = s i *
      Complex.exp ((↑(poincarePolygonAngle v (ν i) / 2) : ℂ) * Complex.I) * U (ν i))
    (hPair : ∀ i, s i * s (τ i) = -(ε i * ε (τ i))) (hBound : (∏ i, ε i) = -1) :
    ∃ A : Fin N → SL(2, ℝ), (∀ i, (QuotientGroup.mk (A i) : PSL2) = ((a i)⁻¹ : Γ).val) ∧
      (∀ i, A (τ i) = (A i)⁻¹) ∧
      ∀ i, vertexOrderedWord ν A i (orderOf (Equiv.Perm.cycleOf ν i)) = 1 := by
  classical
  let ht := nativeDirichletCyclicPairing_involutive hTF F hModel hCompact hCenter
  let E := pairedPolygonEdgeClasses τ ht
  let V := pairedPolygonVertexClasses τ
  let e : Fin N → E := Quotient.mk (involutionSetoid τ ht)
  let c : Fin N → V := Quotient.mk (SameCycle.setoid ν)
  have hn : 3 ≤ N := three_le_affineVertices (nativeComparisonFamily F) hCompact _ hCenter
  have hfree := nativeDirichletCyclicPairing_ne hTF F hModel hCompact hCenter
  let S (i : Fin N) := complexPhaseSignBit (s i)
  let T (i : Fin N) := complexPhaseSignBit (ε i)
  have hSq (i j : Fin N) : (ε i * ε j)^2 = 1 := by rw [mul_pow, hε, hε, one_mul]
  have hP (i : Fin N) : S i + S (τ i) = 1 + T i + T (τ i) := by
    have h := congrArg complexPhaseSignBit (hPair i)
    rw [complexPhaseSignBit_mul (hs i) (hs (τ i)), complexPhaseSignBit_neg (hSq _ _),
      complexPhaseSignBit_mul (hε i) (hε (τ i)), ← add_assoc] at h
    exact h
  have hB : ∑ i, T i = 1 := by
    have h := congrArg complexPhaseSignBit hBound
    rw [complexPhaseSignBit_prod _ _ (fun i _ => hε i), complexPhaseSignBit_neg_one] at h
    exact h
  have hGlobal := paired_polygon_central_sign_parity_of_involutive τ ht hfree (by omega) S T hP hB
  obtain ⟨f, hf⟩ := exists_pairedPolygon_side_flip_kills_vertex_bits τ ht hfree (by omega)
    (⟨0, by omega⟩ : Fin N) S hGlobal
  let A (i : Fin N) := if f (e i) = 0 then L i else -L i
  let s' (i : Fin N) := if f (e i) = 0 then s i else -s i
  have hs' (i : Fin N) : (s' i)^2 = 1 := by
    unfold s'
    split_ifs <;> simp only [neg_sq, hs]
  have hBit (i : Fin N) : complexPhaseSignBit (s' i) = S i + f (e i) := by
    have hAny : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    unfold s'
    split_ifs with he
    · rw [he, add_zero]
    · rw [complexPhaseSignBit_neg (hs i), show f (e i) = 1 from (hAny _).resolve_left he, add_comm]
  have hA (i : Fin N) : (QuotientGroup.mk (A i) : PSL2) = ((a i)⁻¹ : Γ).val := by
    unfold A
    split_ifs
    · exact hL i
    · exact (projective_class_neg_eq _).trans (hL i)
  refine ⟨A, hA, ?_, ?_⟩
  · intro i
    have hEq : e (τ i) = e i := Quotient.sound (Or.inr (ht i))
    unfold A
    rw [hEq]
    split_ifs
    · exact hInverse i
    · rw [hInverse i, WP.Geometry.HyperbolicCollar.specialLinear_inv_neg]
  · have hCorner' (i : Fin N) : realMobiusHalfPhase (A i) (v i) * U i = s' i *
        Complex.exp ((↑(poincarePolygonAngle v (ν i) / 2) : ℂ) * Complex.I) * U (ν i) := by
      unfold A s'
      split_ifs
      · exact hCorner i
      · simp only [realMobiusHalfPhase_neg, neg_mul, hCorner]
    intro i
    let k := orderOf (Equiv.Perm.cycleOf ν i)
    let W := vertexOrderedWord ν A i k
    let J (j : Fin k) := (ν ^ j.val) i
    have hQ : (QuotientGroup.mk W : PSL2) = 1 := by
      dsimp only [W]
      rw [vertexOrderedWord_project_real Γ ν (fun j => (a j)⁻¹) A hA,
        ← nativeDirichletVertexWord_eq_ordered hTF F hModel hCompact hCenter,
        nativeDirichletVertexWord_cycle_one hTF F hModel hCompact hCenter, Subgroup.coe_one]
    apply (projective_relation_positive_iff_halfPhase_one W (v i) hQ).mpr
    apply complexPhaseSignBit_eq_zero.mp
    rw [nativeDirichletLinearVertexCycle_phase_from_corners hTF F hModel hCompact hCenter A hA U s' hU hCorner']
    have hp2 : (∏ j : Fin k, s' (J j))^2 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun j _ => hs' (J j)
    rw [complexPhaseSignBit_neg hp2, complexPhaseSignBit_prod _ _ (fun j _ => hs' (J j))]
    simp_rw [hBit]
    have hfiber := Equiv.sum_comp (vertexCycle_iterates_equiv ν i)
      (fun j : {j : Fin N // c j = c i} => S j.val + f (e j.val))
    change (∑ j : Fin k, (S (J j) + f (e (J j)))) = _ at hfiber
    rw [hfiber]
    exact hf (c i)

#print axioms exists_nativeDirichlet_corrected_linear_side_representatives

end WP.V5.Stage1.CoherentLift

/-! Corrected linear dual-side words give compatible lifts at the original
primal vertices. The resulting primal edge transports cancel on the original
attaching loop. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open Set Equiv.Perm
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

private theorem cycle_iteration_mod {n : ℕ} (ν : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) :
    (ν ^ (k % orderOf (Equiv.Perm.cycleOf ν i))) i = (ν ^ k) i := by
  calc
    _ = ((Equiv.Perm.cycleOf ν i) ^ (k % orderOf (Equiv.Perm.cycleOf ν i))) i := (Equiv.Perm.cycleOf_pow_apply_self ν i _).symm
    _ = ((Equiv.Perm.cycleOf ν i) ^ k) i := by rw [pow_mod_orderOf]
    _ = _ := Equiv.Perm.cycleOf_pow_apply_self ν i k

private theorem corrected_word_depends_on_final_vertex {n : ℕ} {G : Type*} [Group G]
    (ν : Equiv.Perm (Fin n)) (A : Fin n → G) (i : Fin n)
    (hA : vertexOrderedWord ν A i (orderOf (Equiv.Perm.cycleOf ν i)) = 1) (j k : ℕ)
    (he : (ν ^ j) i = (ν ^ k) i) : vertexOrderedWord ν A i j = vertexOrderedWord ν A i k := by
  classical
  let m := orderOf (Equiv.Perm.cycleOf ν i)
  have hm : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  have hClosed : (ν ^ m) i = i := calc
    _ = ((Equiv.Perm.cycleOf ν i) ^ m) i := (Equiv.Perm.cycleOf_pow_apply_self ν i m).symm
    _ = i := by simp only [m, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  have hPeriod (r : ℕ) : vertexOrderedWord ν A i (r + m) = vertexOrderedWord ν A i r := by
    induction r with
    | zero => simpa only [zero_add, vertexOrderedWord_zero] using hA
    | succ r ih =>
      rw [show r + 1 + m = (r + m) + 1 by omega, vertexOrderedWord_succ, vertexOrderedWord_succ, ih,
        pow_add, Equiv.Perm.mul_apply, hClosed]
  have hMod (r : ℕ) : vertexOrderedWord ν A i r = vertexOrderedWord ν A i (r % m) := by
    have hp (q : ℕ) : vertexOrderedWord ν A i (r % m + m * q) = vertexOrderedWord ν A i (r % m) := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show r % m + m * (q + 1) = r % m + m * q + m by ring, hPeriod, ih]
    simpa only [Nat.mod_add_div] using hp (r / m)
  have hmEq : (ν ^ (j % m)) i = (ν ^ (k % m)) i := by
    exact (cycle_iteration_mod ν i j).trans (he.trans (cycle_iteration_mod ν i k).symm)
  have hIdx : (⟨j % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨k % m, Nat.mod_lt _ hm⟩ :=
    permutation_cycle_iterates_injective ν i hmEq
  rw [hMod j, hMod k, show j % m = k % m from congrArg Fin.val hIdx]

private theorem vertex_projection_constant_along_powers {n : ℕ} {X : Type*}
    (ν : Equiv.Perm (Fin n)) (q : Fin n → X) (hq : ∀ i, q (ν i) = q i)
    (i : Fin n) (k : ℕ) : q ((ν ^ k) i) = q i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hq, ih]

/-- The same gauges can be chosen coherently on every actual vertex
cycle, with one arbitrary prescribed initial lift per class. -/
theorem exists_vertex_cycle_gauges {n : ℕ} {G X : Type*} [Group G] [MulAction G X]
    (ν : Equiv.Perm (Fin n)) (A : Fin n → G) (x : Fin n → X)
    (hA : ∀ i, vertexOrderedWord ν A i (orderOf (Equiv.Perm.cycleOf ν i)) = 1)
    (hMove : ∀ i, A i • x i = x (ν i))
    (ref : Quotient (SameCycle.setoid ν) → X) (B : Quotient (SameCycle.setoid ν) → G)
    (hB : ∀ c, B c • ref c = x c.out) :
    ∃ S : Fin n → G, (∀ i, S (ν i) = A i * S i) ∧
      ∀ i, S i • ref (Quotient.mk (SameCycle.setoid ν) i) = x i := by
  classical
  let Q := Quotient (SameCycle.setoid ν)
  let q : Fin n → Q := Quotient.mk _
  have hCycle (i : Fin n) : ν.SameCycle (q i).out i :=
    Quotient.exact (Quotient.out_eq (q i))
  choose index hIndex using fun i => (hCycle i).exists_nat_pow_eq
  let S (i : Fin n) := vertexOrderedWord ν A (q i).out (index i) * B (q i)
  have hq (i : Fin n) : q (ν i) = q i := Quotient.sound (show ν.SameCycle i (ν i) from SameCycle.rfl.apply_right).symm
  have hW (b : Fin n) (k : ℕ) : vertexOrderedWord ν A b k • x b = x ((ν ^ k) b) := by
    induction k with
    | zero => simp
    | succ k ih => rw [vertexOrderedWord_succ, mul_smul, ih, hMove, pow_succ', Equiv.Perm.mul_apply]
  refine ⟨S, ?_, ?_⟩
  · intro i
    have h1 := hIndex (ν i)
    change (ν ^ index (ν i)) (q (ν i)).out = ν i at h1
    rw [hq] at h1
    have h2 : (ν ^ (index i + 1)) (q i).out = ν i := by
      rw [pow_succ', Equiv.Perm.mul_apply, hIndex]
    change vertexOrderedWord ν A (q (ν i)).out (index (ν i)) * B (q (ν i)) =
      A i * (vertexOrderedWord ν A (q i).out (index i) * B (q i))
    rw [hq, corrected_word_depends_on_final_vertex ν A (q i).out (hA _) _ _ (h1.trans h2.symm),
      vertexOrderedWord_succ, hIndex, mul_assoc]
  · intro i
    change (vertexOrderedWord ν A (q i).out (index i) * B (q i)) • ref (q i) = x i
    rw [mul_smul, hB, hW, hIndex]

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "ν" => nativeDirichletVertexCycle hTF F hModel hCompact hCenter

/-- At every original projected vertex, use one actual upper-plane lift.
The same physical projected vertex is used even when two formal cycles
map to it. These exact endpoint gauges respect all corrected pair maps. -/
theorem exists_nativeDirichlet_primal_vertex_gauges
    (A : Fin N → SL(2, ℝ)) (hA : ∀ i, (QuotientGroup.mk (A i) : PSL2) = ((a i)⁻¹ : Γ).val)
    (hWord : ∀ i, vertexOrderedWord ν A i (orderOf (Equiv.Perm.cycleOf ν i)) = 1) :
    let S := nativeSurfaceGroup Γ hTF
    let q (i : Fin N) := projection S (v i)
    ∃ (rep : range q → ℍ) (G : Fin N → SL(2, ℝ)),
      (∀ x, projection S (rep x) = x.val) ∧
      (∀ i, (QuotientGroup.mk (G i) : PSL2) ∈ Γ) ∧
      (∀ i, G i • rep ⟨q i, mem_range_self i⟩ = v i) ∧
      ∀ i, G (ν i) = A i * G i := by
  classical
  let S := nativeSurfaceGroup Γ hTF
  let q (i : Fin N) := projection S (v i)
  let Q := Quotient (SameCycle.setoid ν)
  let r : Fin N → Q := Quotient.mk _
  let project : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))
  let K := Γ.comap project
  let A' (i : Fin N) : K := ⟨A i, by
    change project (A i) ∈ Γ
    rw [show project (A i) = (QuotientGroup.mk (A i) : PSL2) from rfl, hA i]
    exact ((a i)⁻¹ : Γ).property⟩
  have hWord' (i : Fin N) : vertexOrderedWord ν A' i (orderOf (Equiv.Perm.cycleOf ν i)) = 1 := by
    apply Subtype.ext
    exact (vertexOrderedWord_map K.subtype ν A' i _).trans (hWord i)
  let rep (x : range q) := v (Classical.choose x.property)
  have hRep (x : range q) : projection S (rep x) = x.val := Classical.choose_spec x.property
  have hQ (i : Fin N) : q (ν i) = q i := by
    change projection S (v (ν i)) = projection S (v i)
    rw [← nativeDirichletVertexCycle_action hTF F hModel hCompact hCenter]
    exact projection_smul S (a i)⁻¹ (v i)
  have hBase (i : Fin N) : q (r i).out = q i := by
    have h : SameCycle ν (r i).out i := Quotient.exact (Quotient.out_eq (r i))
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact (vertex_projection_constant_along_powers ν q hQ (r i).out k).symm.trans (congrArg q hk)
  let r0 (c : Q) := rep ⟨q c.out, mem_range_self c.out⟩
  have hB (c : Q) : ∃ B : K, B • r0 c = v c.out := by
    have h : projection S (r0 c) = projection S (v c.out) := hRep _
    obtain ⟨b, hb⟩ := (projection_eq_iff S (r0 c) (v c.out)).mp h
    obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (b : PSL2)
    have hK : B ∈ K := by
      change (QuotientGroup.mk B : PSL2) ∈ Γ
      rw [hB]; exact b.property
    exact ⟨⟨B, hK⟩, by change B • r0 c = v c.out; rw [← mk_smul, hB]; exact hb⟩
  choose B hLift using hB
  have hMove (i : Fin N) : A' i • v i = v (ν i) := by
    change A i • v i = v (ν i)
    rw [← mk_smul, hA]
    exact nativeDirichletVertexCycle_action hTF F hModel hCompact hCenter i
  obtain ⟨G, hCycleStep, hGauge⟩ := exists_vertex_cycle_gauges ν A' v hWord' hMove r0 B hLift
  refine ⟨rep, fun i => (G i).val, hRep, fun i => (G i).property, ?_, ?_⟩
  · intro i
    have he : (⟨q (r i).out, mem_range_self (r i).out⟩ : range q) = ⟨q i, mem_range_self i⟩ :=
      Subtype.ext (hBase i)
    exact he ▸ hGauge i
  · exact fun i => congrArg Subtype.val (hCycleStep i)

#print axioms exists_nativeDirichlet_primal_vertex_gauges

end WP.V5.Stage1.CoherentLift

/-! Endpoint gauges give the edge transports on the same primal boundary.
The chronological left product uses the inverse actual deck transport,
as in native fundamental-group monodromy. -/

noncomputable section
set_option autoImplicit false
open Equiv.Perm

namespace WP.V5.Stage1.CoherentLift

variable {n : ℕ} {G : Type*} [Group G]

/-- The inverse deck transport between the two original primal gauges. -/
def primalSideGaugeTransport (ρ : Equiv.Perm (Fin n)) (B : Fin n → G) (i : Fin n) : G :=
  (B (ρ i))⁻¹ * B i

/-- Every initial boundary walk has the exact relative endpoint gauges. -/
theorem primalSideGaugeTransport_word (ρ : Equiv.Perm (Fin n)) (B : Fin n → G)
    (i : Fin n) (k : ℕ) :
    vertexOrderedWord ρ (primalSideGaugeTransport ρ B) i k = (B ((ρ^k) i))⁻¹ * B i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [vertexOrderedWord_succ, ih, pow_succ', Equiv.Perm.mul_apply]
    dsimp only [primalSideGaugeTransport]
    group

/-- In particular the actual original closed boundary word is killed. -/
theorem primalSideGaugeTransport_closed_word (ρ : Equiv.Perm (Fin n)) (B : Fin n → G)
    (i : Fin n) (k : ℕ) (h : (ρ^k) i = i) :
    vertexOrderedWord ρ (primalSideGaugeTransport ρ B) i k = 1 := by
  rw [primalSideGaugeTransport_word, h, inv_mul_cancel]

/-- A paired opposite original primal edge uses the inverse transport. -/
theorem primalSideGaugeTransport_opposite (ρ τ : Equiv.Perm (Fin n)) (hτ : Function.Involutive τ)
    (A B : Fin n → G) (hA : ∀ i, A (τ i) = (A i)⁻¹)
    (hB : ∀ i, B (ρ (τ i)) = A i * B i) (i : Fin n) :
    primalSideGaugeTransport ρ B (τ i) = (primalSideGaugeTransport ρ B i)⁻¹ := by
  have hi := hB (τ i)
  rw [hτ, hA] at hi
  have hOpp : B (τ i) = A i * B (ρ i) := by
    rw [hi]
    group
  simp only [primalSideGaugeTransport]
  rw [hB, hOpp, mul_inv_rev, mul_inv_rev]
  group

#print axioms primalSideGaugeTransport_closed_word
#print axioms primalSideGaugeTransport_opposite

end WP.V5.Stage1.CoherentLift
