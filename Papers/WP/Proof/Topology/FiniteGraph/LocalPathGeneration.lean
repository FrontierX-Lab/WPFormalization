import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

noncomputable section
open Set

namespace WP.Topology.LocalPathGeneration

variable {X : Type*} [TopologicalSpace X] {x : X}
local notation "Q" => Path.Homotopic.Quotient

/-- Close an actual path class by a chosen, already existing path from the basepoint
to each endpoint. No continuity of this choice is needed. -/
def closeClass (P : ∀ y : X, Path x y) {a b : X} (q : Q a b) : FundamentalGroup X x :=
  (Path.Homotopic.Quotient.mk (P a)).trans (q.trans (Path.Homotopic.Quotient.mk (P b)).symm)

@[simp] lemma closeClass_refl (P : ∀ y : X, Path x y) (a : X) :
    closeClass P (Path.Homotopic.Quotient.refl a) = 1 := by
  simp only [closeClass,Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_symm]
  rfl

@[simp] lemma closeClass_cast (P : ∀ y : X, Path x y) {a b a' b' : X}
    (q : Q a b) (ha : a' = a) (hb : b' = b) : closeClass P (q.cast ha hb) = closeClass P q := by
  cases ha
  cases hb
  simp

lemma closeClass_trans (P : ∀ y : X, Path x y) {a b c : X} (q : Q a b) (r : Q b c) :
    closeClass P (q.trans r) = closeClass P r * closeClass P q := by
  simp only [closeClass,FundamentalGroup.mul_def,Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (P b)).symm (Path.Homotopic.Quotient.mk (P b)) _,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

/-- Local generation on an open cover implies generation of every path class.
The subdivision and concatenation homotopy are Mathlib's actual path theorems. -/
theorem closeClass_mem_of_open_cover {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (P : ∀ y : X, Path x y) (H : Subgroup (FundamentalGroup X x))
    (hlocal : ∀ i {a b : X} (γ : Path a b), Set.range γ ⊆ U i → closeClass P (Path.Homotopic.Quotient.mk γ) ∈ H)
    {a b : X} (γ : Path a b) : closeClass P (Path.Homotopic.Quotient.mk γ) ∈ H := by
  have hpU : ∀ i, IsOpen (γ ⁻¹' U i) := fun i => (hU i).preimage γ.continuous
  have hpcover : univ ⊆ ⋃ i, γ ⁻¹' U i := by
    rw [← preimage_iUnion,hcover,preimage_univ]
  obtain ⟨t,ht0,htmono,⟨n,htn⟩,htU⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hpU hpcover
  have hseg (k : ℕ) : closeClass P (Path.Homotopic.Quotient.mk (γ.subpath (t k) (t (k+1)))) ∈ H := by
    obtain ⟨i,hi⟩ := htU k
    apply hlocal i
    rw [Path.range_subpath_of_le _ _ _ (htmono (by omega))]
    rintro y ⟨s,hs,rfl⟩
    exact hi hs
  have hchain (k : ℕ) : closeClass P (Path.Homotopic.Quotient.mk (γ.subpath (t 0) (t k))) ∈ H := by
    induction k with
    | zero => simpa using H.one_mem
    | succ k ih =>
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath γ (t 0) (t k) (t (k+1)),closeClass_trans]
      exact H.mul_mem (hseg k) ih
  have h := hchain n
  rw [ht0,htn n le_rfl,Path.subpath_zero_one,Path.Homotopic.Quotient.mk_cast,closeClass_cast] at h
  exact h

/-- The local criterion closes the subgroup in the actual fundamental group.
Even the basepoint's chosen connecting path need not be constant. -/
theorem subgroup_eq_top_of_open_cover {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (P : ∀ y : X, Path x y) (H : Subgroup (FundamentalGroup X x))
    (hlocal : ∀ i {a b : X} (γ : Path a b), Set.range γ ⊆ U i → closeClass P (Path.Homotopic.Quotient.mk γ) ∈ H) :
    H = ⊤ := by
  have hq (q : FundamentalGroup X x) : closeClass P q ∈ H := by
    obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact closeClass_mem_of_open_cover U hU hcover P H hlocal γ
  apply top_unique
  intro g hg
  let p : FundamentalGroup X x := Path.Homotopic.Quotient.mk (P x)
  have h := hq (p*g*p⁻¹)
  have he : closeClass P (p*g*p⁻¹) = g := by
    change p⁻¹*(p*g*p⁻¹)*p = g
    group
  exact he ▸ h

end WP.Topology.LocalPathGeneration
