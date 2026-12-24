import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAxisBoundDetermine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAxisBoundShape

/-! Bounded-axis data determine every descendant by length and then decreasing square sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound

open Universal

open WP.Analysis.DifferentialPolynomials
local notation "P" => topologicalPsiTheory

private theorem primitive {g : ℕ} (hg : 3 ≤ g) (H : Tests g) (L : List ℤ)
    (hd : ∀ i ∈ L, 2 ≤ i) (hs : L.sum = 3 * (g : ℤ) - 3 + L.length)
    (ih : ∀ e : List ℤ, e.length < L.length → geometricPsi g e = (P).psi g e)
    (hh : ∀ e : List ℤ, e.length = L.length → squares L < squares e →
      geometricPsi g e = (P).psi g e) :
    geometricPsi g L = (P).psi g L := by
  obtain ⟨p,d,a,hp,ha,hh₀,hb⟩ := split_band L hd hs
  have hd' (i : ℤ) (hi : i ∈ d) : 2 ≤ i :=
    hd i (hp.mem_iff.mpr (List.mem_append_right _ hi))
  have hlen := hp.length_eq
  have hsum := hp.sum_eq
  have hs' : (p.map Int.ofNat).sum = (p.sum : ℤ) := by simp; rfl
  rw [List.length_append,List.length_map] at hlen
  rw [List.sum_append,hs'] at hsum
  have ht := Descendant.twice d hd'
  let m := (d.sum - d.length).toNat
  have hm : d.sum = (m : ℤ) + d.length := by unfold m; omega
  have hm' : m + p.sum = 3 * g - 3 + p.length := by omega
  apply Descendant.use_permutation P hp
  apply sub_eq_zero.mp
  refine determine_residual hg H p ha hm' d hd' hm ?_ ?_
  · intro e he
    exact sub_eq_zero.mpr (ih _ (by rw [List.length_append,List.length_map]; omega))
  intro e he hl hr ht' hn
  apply balanced_min hh₀ hb he hl hr ht'
  by_contra! he'
  apply hn
  refine sub_eq_zero.mpr (hh _ ?_ ?_)
  · rw [List.length_append,List.length_map]
    omega
  rw [squares_perm hp,squares_append,squares_append]
  exact add_lt_add_right he' _

theorem agree {g : ℕ} (hg : 3 ≤ g) (H : Tests g) (d : List ℤ) :
    geometricPsi g d = (P).psi g d := by
  suffices ∀ n : ℕ, ∀ L : List ℤ, L.length = n → geometricPsi g L = (P).psi g L from
    this d.length d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let N := 3 * (g : ℤ) - 3 + n
    have aux : ∀ k : ℕ, ∀ L : List ℤ, L.length = n → N ^ 2 - squares L < k →
        geometricPsi g L = (P).psi g L := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k hk =>
        intro L hL hq
        have shorter (e : List ℤ) (he : e.length < L.length) :
            geometricPsi g e = (P).psi g e := ih _ (he.trans_eq hL) e rfl
        refine Descendant.reduce P geometricPsi_dilaton g L shorter ?_
        intro hp hs _
        have hu : squares L ≤ N ^ 2 := by
          have he : L.sum = N := by rw [hs,hL]
          rw [← he]
          exact squares_le L hp
        exact primitive hg H L hp hs shorter fun e he h =>
          hk (k-1) (by omega) e (he.trans hL) (by omega)
    intro L hL
    exact aux ((N ^ 2 - squares L).toNat + 1) L hL (by omega)

theorem six (h : ∀ (i j n : ℕ), 1 ≤ i → 1 ≤ j → i + j ≤ WP.dimension 6 (2 + n) →
      mixedGap P 6 (i :: j :: List.replicate n 0) (WP.dimension 6 (2 + n) - (i + j)) = 0)
    (d : List ℤ) : geometricPsi 6 d = (P).psi 6 d := by
  refine agree (by decide) ?_ d
  intro p n hl hu hp hs
  have he : p.length = 2 := by omega
  rcases p with _ | ⟨i,_ | ⟨j, _ | ⟨k,p⟩⟩⟩ <;> try simp at he
  simp only [List.sum_cons,List.sum_nil,add_zero] at hs ⊢
  exact h i j n (hp _ (by simp)) (hp _ (by simp)) hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound
