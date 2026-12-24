import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinExcess

/-! For fixed length remove the three smallest positive insertions in descending order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

def cost (i : ℕ) := if i = 0 then 0 else 4 - i

def weight (d : List ℕ) := (d.map cost).sum

theorem weight_cons (i : ℕ) (d : List ℕ) : weight (i :: d) = cost i + weight d := by
  simp [weight]

theorem weight_perm {d e : List ℕ} (h : d.Perm e) : weight d = weight e :=
  (h.map cost).sum_eq

theorem cost_gt {i : ℕ} (hi : i ∈ Set.Icc 1 3) {j : ℕ} (hj : j = 0 ∨ i < j) :
    cost j < cost i := by
  rw [Set.mem_Icc] at hi
  unfold cost
  split_ifs <;> omega

def Samples (g : ℕ) : Prop :=
  ∀ d : List ℕ, 0 < d.length → (d.length = 1 ∨ size d ≤ dimension g d.length) →
    (d.length = 1 ∨ ∀ i ∈ d, i = 0 ∨ 4 ≤ i) →
    (∃ i ∈ d, i ≠ 0) → d.sum ≤ dimension g d.length →
    geometricKappaSum g d = External.kappaPsiSum P g d

variable {P} {g : ℕ} {d : List ℕ}

theorem from_sample (hg : 3 ≤ g) (H : Samples P g)
    (hn : 0 < d.length) (hl : d.length = 1 ∨ size d ≤ dimension g d.length)
    (hd : d.length = 1 ∨ ∀ i ∈ d, i = 0 ∨ 4 ≤ i) : Matches P g d := by
  intro m hm
  have he : m = deficit g d := by unfold deficit; omega
  rw [he,mixed_iff]
  by_cases hz : ∃ i ∈ d, i ≠ 0
  · exact H d hn hl hd hz (by omega)
  push Not at hz
  have hs : Stable g d.length := by unfold Stable; omega
  have hr : d = List.replicate d.length 0 := List.eq_replicate_iff.mpr ⟨rfl,hz⟩
  rw [hr]
  exact Cutting.actual_cusp_kappa P hn hs

theorem lower_cost (hg : 3 ≤ g) (H : Samples P g) (hn : 2 ≤ d.length)
    (hs : ∀ e : List ℕ, e.length + 1 = d.length → Matches P g e)
    (hw : ∀ e : List ℕ, e.length = d.length → weight e < weight d → Matches P g e) :
    Matches P g d := by
  by_cases h : ∃ i ∈ d, i ∈ Set.Icc 1 3
  · obtain ⟨i,hi,ht⟩ := h
    let u := d.erase i
    have hp : d.Perm (i :: u) := List.perm_cons_erase hi
    have hu : u.length + 1 = d.length := hp.length_eq.symm
    have hm := hs u hu
    have hv (j : ℕ) (hj : j = 0 ∨ i < j) : Matches P g (j :: u) := by
      apply hw (j :: u) hu
      rw [weight_perm hp,weight_cons,weight_cons]
      exact Nat.add_lt_add_right (cost_gt ht hj) _
    apply move_match hp
    rw [Set.mem_Icc] at ht
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl
    · exact one_of hg hm fun j hj => hv j (.inr hj)
    · exact two_of hg hm fun j hj => hv j (.inr hj)
    exact three_of hg hm (hv 0 (.inl rfl)) (fun j _ => hs _ (by rw [List.length_set,hu]))
      (fun j hj => hv j (.inr hj))
  by_cases hl : size d ≤ dimension g d.length
  · apply from_sample hg H (by omega) (.inr hl)
    right
    intro i hi
    have ht : i ∉ Set.Icc 1 3 := fun h' => h ⟨i,hi,h'⟩
    rw [Set.mem_Icc] at ht
    omega
  exact excess hg d.length hs d rfl (by omega)

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
