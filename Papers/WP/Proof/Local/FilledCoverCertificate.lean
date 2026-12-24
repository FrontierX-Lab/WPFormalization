import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Finite covers on a compact observation window. Truncated distances to the
centers retain their meaning even when the centers lie outside the window. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric

namespace WP.V5.Spectral.PlanarCutoffs.SphereNet

variable {X Y : Type*}

abbrev ObsData (X : Type*) := (X → ℝ) × (X → X → ℝ)
abbrev CoverData (X : Type*) (n : ℕ) (δ E : ℝ) :=
  (X → Icc (0 : ℝ) 1) × (X → Fin n → Icc (0 : ℝ) δ) × (Fin n → Icc (0 : ℝ) (E + 1))

def SupportsCover (n : ℕ) (δ d R E : ℝ) (p : ObsData X) (a : CoverData X n δ E) : Prop :=
  (∀ x, p.1 x < δ → (a.1 x).val = 1) ∧
  (∀ x, R < p.1 x → (a.1 x).val = 0) ∧
  (∀ x, ∃ i, (a.2.1 x i).val ≤ d) ∧
  (∀ x y i, |(a.2.1 x i).val - (a.2.1 y i).val| ≤ p.2 x y) ∧
  (∀ x y i, (a.2.1 x i).val < δ → (a.2.1 y i).val < δ →
    p.2 x y ≤ (a.2.1 x i).val + (a.2.1 y i).val ∧
    |(a.1 x).val - (a.1 y).val| ≤ (a.2.2 i).val * p.2 x y) ∧
  ∑ i, (a.2.2 i).val ^ 2 ≤ E

def CertSet (X : Type*) (n : ℕ) (δ d R E : ℝ) : Set (ObsData X) :=
  {p | ∃ a, SupportsCover n δ d R E p a}

private theorem closed_all {Z : Type*} [TopologicalSpace Z] {ι : Type*}
    {P : Z → ι → Prop} (h : ∀ i, IsClosed {z | P z i}) : IsClosed {z | ∀ i, P z i} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

private theorem closed_guard {Z : Type*} [TopologicalSpace Z] {P Q : Z → Prop}
    (h : IsOpen {z | P z}) (h' : IsClosed {z | Q z}) :
    IsClosed {z | P z → Q z} := by
  simp_rw [imp_iff_not_or]
  exact h.isClosed_compl.union h'

set_option maxHeartbeats 1000000 in
-- The compact projection argument involves nested functions with dependent interval types.
/-- Existence of the certificate is closed for pointwise convergence of both
root distances and all pairwise distances. -/
theorem isClosed_certSet (n : ℕ) (δ d R E : ℝ) : IsClosed (CertSet X n δ d R E) := by
  let S : Set (ObsData X × CoverData X n δ E) := {q | SupportsCover n δ d R E q.1 q.2}
  have hs : IsClosed S := by
    unfold S SupportsCover
    simp only [ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
    · apply closed_all
      intro x
      exact closed_guard (isOpen_lt (by fun_prop) continuous_const)
        (isClosed_eq (by fun_prop) continuous_const)
    · apply closed_all
      intro x
      exact closed_guard (isOpen_lt continuous_const (by fun_prop))
        (isClosed_eq (by fun_prop) continuous_const)
    · apply closed_all
      intro x
      rw [ofPred_exists]
      apply isClosed_iUnion_of_finite
      intro i
      exact isClosed_le (by fun_prop) continuous_const
    · refine closed_all fun x => closed_all fun y => closed_all fun i => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
    · refine closed_all fun x => closed_all fun y => closed_all fun i => ?_
      refine closed_guard (isOpen_lt (by fun_prop) continuous_const) ?_
      refine closed_guard (isOpen_lt (by fun_prop) continuous_const) ?_
      rw [ofPred_and]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))
    · exact isClosed_le (by fun_prop) continuous_const
  have he : CertSet X n δ d R E = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨(p,a),ha,rfl⟩
    · rintro ⟨⟨p,a⟩,ha,rfl⟩
      exact ⟨a,ha⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

theorem pull_certSet {n : ℕ} {δ d R E : ℝ} {p : ObsData Y}
    (h : p ∈ CertSet Y n δ d R E) (j : X → Y) :
    ((fun x => p.1 (j x)), fun x y => p.2 (j x) (j y)) ∈ CertSet X n δ d R E := by
  obtain ⟨a,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨(a.1 ∘ j, a.2.1 ∘ j, a.2.2), fun x => h₁ (j x), fun x => h₂ (j x),
    fun x => h₃ (j x), fun x y => h₄ (j x) (j y), fun x y => h₅ (j x) (j y), h₆⟩

/-- A finite open ball cover of a compact space has a positive slack
chosen from a fixed countable sequence. -/
theorem cover_slack [MetricSpace X] [CompactSpace X] {n : ℕ}
    (s : Fin n → X) (δ : ℝ) (h : ∀ x, ∃ i, x ∈ ball (s i) δ) :
    ∃ k : ℕ, ∀ x, ∃ i, dist x (s i) ≤ δ - 1 / ((k : ℝ) + 1) := by
  let U (k : ℕ) := ⋃ i, ball (s i) (δ - 1 / ((k : ℝ) + 1))
  have he : (univ : Set X) ⊆ ⋃ k, U k := by
    intro x _
    obtain ⟨i,hi⟩ := h x
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball.mp hi))
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, mem_ball.mpr (by linarith)⟩⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => isOpen_iUnion fun _ => isOpen_ball) he
  refine ⟨F.sup id,fun x => ?_⟩
  obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hle : k ≤ F.sup id := Finset.le_sup (f := id) hk
  exact ⟨i,(mem_ball.mp hi).le.trans (sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)) _)⟩

theorem cover_certificate [MetricSpace X] [CompactSpace X] {n : ℕ} (o : X)
    {δ R E : ℝ} (hδ : 0 < δ) (f : X → ℝ) (s : Fin n → X) (K : Fin n → NNReal)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hp : ∀ x ∈ ball o δ, f x = 1)
    (hz : ∀ x, R ≤ dist x o → f x = 0) (hs : ∀ x, ∃ i, x ∈ ball (s i) δ)
    (hl : ∀ i, LipschitzOnWith (K i) f (ball (s i) δ))
    (hE : ∑ i, (K i : ℝ) ^ 2 ≤ E) :
    ∃ k : ℕ, ((fun x => dist x o), dist) ∈ CertSet X n δ (δ - 1 / ((k : ℝ) + 1)) R E := by
  have hK (i) : (K i : ℝ) ≤ E + 1 := by
    have h : (K i : ℝ) ^ 2 ≤ E := (Finset.single_le_sum
      (f := fun j => (K j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hE
    nlinarith [sq_nonneg ((K i : ℝ) - 1)]
  let r (x : X) (i : Fin n) : Icc (0 : ℝ) δ :=
    ⟨min (dist x (s i)) δ, le_min dist_nonneg hδ.le, min_le_right _ _⟩
  have hm (x : X) (i : Fin n) (h : (r x i).val < δ) :
      dist x (s i) < δ ∧ (r x i).val = dist x (s i) := by
    have hh : dist x (s i) < δ := lt_of_not_ge fun hn => h.not_ge (le_min hn le_rfl)
    exact ⟨hh,min_eq_left hh.le⟩
  obtain ⟨k,hk⟩ := cover_slack s δ hs
  refine ⟨k, (fun x => ⟨f x,hf x⟩, r, fun i => ⟨K i, (K i).coe_nonneg, hK i⟩),
    fun x hx => hp x (mem_ball.mpr hx),fun x hx => hz x hx.le,?_,?_,?_,hE⟩
  · intro x
    obtain ⟨i,hi⟩ := hk x
    exact ⟨i, (min_le_left _ _).trans hi⟩
  · intro x y i
    change |min (dist x (s i)) δ - min (dist y (s i)) δ| ≤ dist x y
    have h := abs_dist_sub_le x y (s i)
    have h₀ : 0 ≤ dist x y := dist_nonneg
    rw [abs_le] at h ⊢
    rcases le_total (dist x (s i)) δ with h₁|h₁ <;>
      rcases le_total (dist y (s i)) δ with h₂|h₂ <;>
      simp only [min_eq_left, min_eq_right, h₁, h₂] <;> constructor <;> linarith
  · intro x y i hx hy
    obtain ⟨h₁,hx'⟩ := hm x i hx
    obtain ⟨h₂,hy'⟩ := hm y i hy
    refine ⟨?_,?_⟩
    · change dist x y ≤ (r x i).val + (r y i).val
      rw [hx',hy']
      exact dist_triangle_right x y (s i)
    · exact (Real.dist_eq (f x) (f y)) ▸
        (hl i).dist_le_mul x (mem_ball.mpr h₁) y (mem_ball.mpr h₂)

end WP.V5.Spectral.PlanarCutoffs.SphereNet
