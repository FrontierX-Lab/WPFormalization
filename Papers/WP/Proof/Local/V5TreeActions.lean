import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Group.Subgroup.Basic
import Papers.WP.Proof.Local.TreeElliptic

/-! The exact simplicial-tree facts used by the based-word support argument.
These are actual tree actions by permutations preserving adjacency. They do not
assert that a surface decomposition's Bass–Serre tree has been constructed. -/

noncomputable section
open Set

namespace WP.V5.Local.TreeActions
universe u v
variable {V : Type u} {H : Type v} [Group H]

/-- An invariant bi-infinite geodesic translated by a nonzero integer. -/
def IsHyperbolic (G : SimpleGraph V) (a : Equiv.Perm V) : Prop :=
  ∃ axis : ℤ → V, ∃ t : ℤ, t ≠ 0 ∧
    (∀ m n : ℤ, G.dist (axis m) (axis n) = (m - n).natAbs) ∧
    ∀ n : ℤ, a (axis n) = axis (n + t)

/-- No group element exchanges the endpoints of an edge. -/
def WithoutInversions (G : SimpleGraph V) (ρ : H →* Equiv.Perm V) : Prop :=
  ∀ h x y, G.Adj x y → ¬(ρ h x = y ∧ ρ h y = x)

/-- Actual fixed vertices, not a supplied collection of fixed subtrees. -/
def fixedVertices (ρ : H →* Equiv.Perm V) (h : H) : Set V := {v | ρ h v = v}

section HyperbolicAxis

open SimpleGraph
open scoped Sym2

private theorem dist_eq_walk_length (G : SimpleGraph V) (hG : G.IsTree)
    {p q : V} (w : G.Walk p q) (hw : w.IsPath) : G.dist p q = w.length := by
  obtain ⟨z,hz⟩ := (hG.connected.preconnected p q).exists_walk_length_eq_dist
  have hzP := z.isPath_of_length_eq_dist hz
  rw [(hG.existsUnique_path p q).unique hw hzP, hz]

private theorem dist_getVert_le (G : SimpleGraph V) {p q : V} (w : G.Walk p q)
    {i j : ℕ} (hij : i ≤ j) : G.dist (w.getVert i) (w.getVert j) ≤ j-i := by
  have h := G.dist_le ((w.drop i).take (j-i))
  have hLength : ((w.drop i).take (j-i)).length ≤ j-i := by
    rw [Walk.take_length]
    exact min_le_left _ _
  simpa only [Walk.drop_getVert,Nat.add_sub_of_le hij] using h.trans hLength

private theorem getVert_ne_of_ne (G : SimpleGraph V) {p q : V} (w : G.Walk p q)
    (hw : w.IsPath) {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) (hne : i ≠ j) :
    w.getVert i ≠ w.getVert j := by
  rw [w.getVert_eq_support_getElem hi, w.getVert_eq_support_getElem hj]
  exact fun h => hne (hw.support_nodup.getElem_inj_iff.mp h)

/-- A bi-infinite walk without immediate reversals is geodesic in a tree. -/
private theorem graph_dist_of_reduced_axis (G : SimpleGraph V) (hG : G.IsTree)
    (axis : ℤ → V) (hadj : ∀ t, G.Adj (axis t) (axis (t+1)))
    (hback : ∀ t, axis t ≠ axis (t+2)) :
    ∀ m n, G.dist (axis m) (axis n) = (m-n).natAbs := by
  classical
  have he (m : ℤ) : s(axis (m-1), axis m) ≠ s(axis m, axis (m+1)) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact (hadj (m-1)).ne (by simpa using h.1)
    · have hi : m - 1 + 2 = m + 1 := by omega
      exact hback (m-1) (by simpa only [hi] using h.1)
  have walk (k : ℕ) (m : ℤ) :
      ∃ p : G.Walk (axis m) (axis (m + (k : ℤ))), p.length = k ∧
        List.IsChain (· ≠ ·) (s(axis (m-1), axis m) :: p.edges) := by
    induction k generalizing m with
    | zero =>
      refine ⟨Walk.nil.copy rfl (by simp), ?_, ?_⟩ <;> simp
    | succ k ih =>
      obtain ⟨p, hpLen, hpChain⟩ := ih (m+1)
      have hend : m+1+(k:ℤ) = m+((k+1:ℕ):ℤ) := by omega
      refine ⟨(Walk.cons (hadj m) p).copy rfl (congrArg axis hend), ?_, ?_⟩
      · simp [hpLen]
      · simp only [Walk.edges_copy, Walk.edges_cons, List.isChain_cons_cons]
        refine ⟨he m, ?_⟩
        have hsub : m+1-1 = m := by omega
        simpa only [hsub] using hpChain
  have hdist (m n : ℤ) (hmn : m ≤ n) : G.dist (axis m) (axis n) = (m-n).natAbs := by
    let k := (n-m).toNat
    have hk : m + (k : ℤ) = n := by dsimp [k]; omega
    obtain ⟨p, hpLen, hpChain⟩ := walk k m
    have hp : p.IsPath := (hG.isAcyclic.isPath_iff_isChain p).mpr (List.isChain_cons.mp hpChain).2
    have heq := (dist_eq_walk_length G hG p hp).trans hpLen
    rw [hk] at heq
    have hnat : (m-n).natAbs = k := by dsimp [k]; omega
    exact heq.trans hnat.symm
  intro m n
  rcases le_total m n with h | h
  · exact hdist m n h
  · rw [G.dist_comm, hdist n m h]
    omega

/-- A shortest displacement path extends to the translation axis. Its translates
cannot reverse an edge, since that would shorten the displacement or invert an edge. -/
private theorem hyperbolic_of_no_fixed (G : SimpleGraph V) (hG : G.IsTree)
    (ρ : H →* Equiv.Perm V)
    (hadj : ∀ h x y, G.Adj (ρ h x) (ρ h y) ↔ G.Adj x y)
    (hinv : WithoutInversions G ρ) (g : H) (hfree : ∀ p : V, ρ g p ≠ p) :
    IsHyperbolic G (ρ g) := by
  classical
  obtain ⟨q⟩ := hG.connected.nonempty
  have hex : ∃ d : ℕ, ∃ p : V, G.dist p (ρ g p) = d := ⟨_, q, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hmin (x : V) : G.dist p (ρ g p) ≤ G.dist x (ρ g x) :=
    hp.trans_le (Nat.find_min' hex ⟨x, rfl⟩)
  obtain ⟨w, hw⟩ := (hG.connected.preconnected p (ρ g p)).exists_walk_length_eq_dist
  have hwP := w.isPath_of_length_eq_dist hw
  have hlen : 0 < w.length := by
    rw [hw]
    exact Nat.pos_of_ne_zero ((hG.connected.dist_eq_zero_iff).not.mpr (hfree p).symm)
  have hturn : w.getVert (w.length-1) ≠ ρ g (w.getVert 1) := by
    intro h
    by_cases hone : w.length = 1
    · have he : w.getVert 1 = ρ g p := by rw [← hone]; exact w.getVert_length
      have hAdj : G.Adj p (ρ g p) := by
        have hh := w.adj_getVert_succ hlen
        simpa [he] using hh
      apply hinv g p (ρ g p) hAdj
      rw [hone, Nat.sub_self, Walk.getVert_zero, he] at h
      exact ⟨rfl, h.symm⟩
    · have hNat : 1 ≤ w.length - 1 := by omega
      have hsmall := dist_getVert_le G w hNat
      rw [h] at hsmall
      have he := hmin (w.getVert 1)
      omega
  let d : ℤ := (w.length : ℤ)
  have hd : 0 < d := by dsimp [d]; omega
  let axis (t : ℤ) : V := ρ (g ^ (t / d)) (w.getVert (t % d).toNat)
  have htranslate (r q : ℤ) : axis (r + q*d) = ρ (g ^ q) (axis r) := by
    unfold axis
    rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hd.ne',
      add_comm (r/d) q, zpow_add, map_mul, Equiv.Perm.mul_apply]
  have hperiod (r : ℤ) : axis (r+d) = ρ g (axis r) := by
    simpa using htranslate r 1
  have hinside {r : ℤ} (hr0 : 0 ≤ r) (hrd : r < d) : axis r = w.getVert r.toNat := by
    simp [axis, Int.ediv_eq_zero_of_lt hr0 hrd, Int.emod_eq_of_lt hr0 hrd]
  have hsegment {r : ℤ} (hr0 : 0 ≤ r) (hrd : r ≤ d) : axis r = w.getVert r.toNat := by
    rcases hrd.eq_or_lt with rfl | hl
    · have hzero : axis 0 = p := by simpa using hinside le_rfl hd
      simpa [hzero, d, w.getVert_length] using hperiod 0
    · exact hinside hr0 hl
  have hfund (r : ℤ) (hr0 : 0 ≤ r) (hrd : r < d) : G.Adj (axis r) (axis (r+1)) := by
    rw [hsegment hr0 hrd.le, hsegment (by omega : 0 ≤ r+1) (by omega : r+1 ≤ d)]
    have hNat : r.toNat < w.length := by dsimp [d] at hrd; omega
    have hh := w.adj_getVert_succ hNat
    have hcast : (r+1).toNat = r.toNat + 1 := by omega
    simpa only [hcast] using hh
  have hback (r : ℤ) (hr0 : 0 ≤ r) (hrd : r < d) : axis r ≠ axis (r+2) := by
    rw [hsegment hr0 hrd.le]
    by_cases hIn : r+2 ≤ d
    · rw [hsegment (by omega : 0 ≤ r+2) hIn]
      apply getVert_ne_of_ne G w hwP <;> dsimp [d] at hrd hIn <;> omega
    · have he : r+2 = 1+d := by omega
      rw [he, hperiod, hsegment (by omega : 0 ≤ (1:ℤ)) (by omega : 1 ≤ d)]
      have hcast : r.toNat = w.length - 1 := by dsimp [d] at hrd hIn; omega
      rw [hcast]
      exact hturn
  have hadjAx (t : ℤ) : G.Adj (axis t) (axis (t+1)) := by
    let r := t % d
    let q := t / d
    have hre : r + q*d = t := Int.emod_add_ediv_mul t d
    have h0 : 0 ≤ r := Int.emod_nonneg _ hd.ne'
    have hlt : r < d := Int.emod_lt_of_pos _ hd
    rw [← hre, show r+q*d+1 = r+1+q*d by omega, htranslate, htranslate]
    exact (hadj _ _ _).2 (hfund r h0 hlt)
  have hbackAx (t : ℤ) : axis t ≠ axis (t+2) := by
    let r := t % d
    let q := t / d
    have hre : r + q*d = t := Int.emod_add_ediv_mul t d
    have h0 : 0 ≤ r := Int.emod_nonneg _ hd.ne'
    have hlt : r < d := Int.emod_lt_of_pos _ hd
    rw [← hre, show r+q*d+2 = r+2+q*d by omega, htranslate, htranslate]
    exact fun he => hback r h0 hlt ((ρ (g^q)).injective he)
  exact ⟨axis, d, hd.ne', graph_dist_of_reduced_axis G hG axis hadjAx hbackAx, fun r => (hperiod r).symm⟩

end HyperbolicAxis

/-- Disjoint fixed subtrees of two elliptic elements force a hyperbolic product. -/
theorem hyperbolic_product_of_disjoint_fixed (G : SimpleGraph V) (hG : G.IsTree)
    (ρ : H →* Equiv.Perm V)
    (hadj : ∀ h x y, G.Adj (ρ h x) (ρ h y) ↔ G.Adj x y)
    (hinv : WithoutInversions G ρ) (a b : H)
    (ha : (fixedVertices ρ a).Nonempty) (hb : (fixedVertices ρ b).Nonempty)
    (hdisj : Disjoint (fixedVertices ρ a) (fixedVertices ρ b)) :
    IsHyperbolic G (ρ (a * b)) := by
  apply hyperbolic_of_no_fixed G hG ρ hadj hinv
  intro x hx
  let E (g : H) : G ≃g G := ⟨ρ g,fun {x y} => hadj g x y⟩
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  have hax : E a (E b x) = x := by
    change ρ a (ρ b x) = x
    rwa [← Equiv.Perm.mul_apply, ← map_mul]
  obtain ⟨z, hzA, hzB⟩ := fixed_sets_meet_of_product_fixes G hG (E a) (E b)
    (show E a p = p from hp) (show E b q = q from hq) hax
  exact hdisj.le_bot ⟨hzA, hzB⟩

/-- Finite Helly for nonempty subtrees, including the empty-family case. -/
theorem finite_subtree_helly {ι : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    (I : Finset ι) (s : ι → Set V)
    (hconn : ∀ i ∈ I, (G.induce (s i)).Connected)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (s i ∩ s j).Nonempty) :
    ∃ v : V, ∀ i ∈ I, v ∈ s i :=
  finite_subtree_helly_proved G hG I s hconn hpair

/-- The exact finite-generator common-fixed-vertex consequence used in W.2. -/
theorem common_fixed_vertex (G : SimpleGraph V) (hG : G.IsTree)
    (ρ : H →* Equiv.Perm V)
    (hadj : ∀ h x y, G.Adj (ρ h x) (ρ h y) ↔ G.Adj x y)
    (_hinv : WithoutInversions G ρ) (B : Finset H)
    (hgen : ∀ a ∈ B, (fixedVertices ρ a).Nonempty)
    (hprod : ∀ a ∈ B, ∀ b ∈ B, (fixedVertices ρ (a * b)).Nonempty) :
    ∃ v : V, ∀ a ∈ B, ρ a v = v := by
  let E (g : H) : G ≃g G := ⟨ρ g,fun {x y} => hadj g x y⟩
  apply finite_subtree_helly G hG B (fixedVertices ρ)
  · intro g hg
    exact connected_fixed_vertices G hG (E g) (hgen g hg)
  · intro a ha b hb _
    obtain ⟨p,hp⟩ := hgen a ha
    obtain ⟨q,hq⟩ := hgen b hb
    obtain ⟨x,hx⟩ := hprod a ha b hb
    have hax : E a (E b x) = x := by
      change ρ a (ρ b x) = x
      rw [← Equiv.Perm.mul_apply,← map_mul]
      exact hx
    obtain ⟨z,hzA,hzB⟩ := fixed_sets_meet_of_product_fixes G hG (E a) (E b)
      (show E a p = p from hp) (show E b q = q from hq) hax
    exact ⟨z,hzA,hzB⟩

end WP.V5.Local.TreeActions
