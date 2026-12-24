import Mathlib

/-! Exact finite complementary-allocation bookkeeping from Appendix S.
The structure contains only nonnegative topological data, stability, Euler/label
constraints and a maximal-root choice. It has no volume, tail estimate or limit
field. All complexities use integers, including genus-zero vertices. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Finset

structure ComplementaryAllocation where
  g : ℕ
  n : ℕ
  carrierGenus : ℕ
  carrierCusps : ℕ
  slots : ℕ
  selfPairs : ℕ
  blocks : ℕ
  degree : Fin blocks → ℕ
  genus : Fin blocks → ℕ
  cusps : Fin blocks → ℕ
  root : Fin blocks
  slots_pos : 1 ≤ slots
  degree_pos : ∀ i, 1 ≤ degree i
  slot_budget : (∑ i, degree i) + 2 * selfPairs = slots
  genus_budget : (∑ i, (genus i : ℤ)) =
    (g : ℤ) - carrierGenus - slots + selfPairs + blocks
  cusp_budget : (∑ i, cusps i) + carrierCusps = n
  carrier_stable : 1 ≤ 2 * (carrierGenus : ℤ) + carrierCusps + slots - 2
  component_stable : ∀ i, 1 ≤ 2 * (genus i : ℤ) + cusps i + degree i - 2
  root_stable_before_cusps : 1 ≤ 2 * (genus root : ℤ) - 2 + degree root
  root_maximal : ∀ i,
    2 * (genus i : ℤ) - 2 + degree i ≤ 2 * (genus root : ℤ) - 2 + degree root

namespace ComplementaryAllocation

def topologicalIndex (D : ComplementaryAllocation) (i : Fin D.blocks) : ℤ :=
  2 * (D.genus i : ℤ) - 2 + D.degree i

def fullIndex (D : ComplementaryAllocation) (i : Fin D.blocks) : ℤ :=
  D.topologicalIndex i + D.cusps i - 1

def oneLeaves (D : ComplementaryAllocation) : Finset (Fin D.blocks) :=
  Finset.univ.filter fun i => D.genus i = 0 ∧ D.degree i = 1

def twoVertices (D : ComplementaryAllocation) : Finset (Fin D.blocks) :=
  Finset.univ.filter fun i => D.genus i = 0 ∧ D.degree i = 2

def stableVertices (D : ComplementaryAllocation) : Finset (Fin D.blocks) :=
  Finset.univ.filter fun i => 1 ≤ D.topologicalIndex i

def carrierComplexity (D : ComplementaryAllocation) : ℤ :=
  2 * (D.carrierGenus : ℤ) + D.carrierCusps + D.slots - 2

def H (D : ComplementaryAllocation) : ℤ := ∑ i ∈ D.stableVertices, D.topologicalIndex i

def K (D : ComplementaryAllocation) : ℤ := D.H - D.stableVertices.card

def deltaTopology (D : ComplementaryAllocation) : ℤ := 2 * (D.g : ℤ) - 2 - D.K

def baseCusps (D : ComplementaryAllocation) : ℤ :=
  D.carrierCusps + 2 * (D.oneLeaves.card : ℤ) + D.twoVertices.card

def baseDeficit (D : ComplementaryAllocation) : ℤ :=
  D.carrierComplexity + D.blocks - 1

def outsideTopology (D : ComplementaryAllocation) : ℤ :=
  ∑ i ∈ D.stableVertices.erase D.root, (D.topologicalIndex i - 1)

def extraCusps (D : ComplementaryAllocation) : ℤ :=
  (∑ i ∈ Finset.univ.erase D.root, (D.cusps i : ℤ)) -
    2 * (D.oneLeaves.card : ℤ) - D.twoVertices.card

def rootDeficit (D : ComplementaryAllocation) : ℤ :=
  2 * (D.g : ℤ) + D.n - 3 - D.fullIndex D.root

def maximalFullIndex (D : ComplementaryAllocation) : ℤ :=
  (Finset.univ.image D.fullIndex).max' (by
    exact ⟨D.fullIndex D.root, Finset.mem_image.mpr ⟨D.root, Finset.mem_univ _, rfl⟩⟩)

def deficit (D : ComplementaryAllocation) : ℤ :=
  2 * (D.g : ℤ) + D.n - 3 - D.maximalFullIndex

/-- S.5 and its surrounding exact split. The root maximizes topology before
cusps, so only delta<=delta_star is asserted for the full factorial index. -/
theorem deficit_split (D : ComplementaryAllocation) :
    D.H = 2 * (D.g : ℤ) - 2 * D.carrierGenus - D.slots + D.oneLeaves.card ∧
    D.baseDeficit = D.deltaTopology + D.baseCusps - 1 ∧
    0 ≤ D.deltaTopology ∧ 0 ≤ D.extraCusps ∧ 0 ≤ D.outsideTopology ∧
    D.baseCusps ≤ D.baseDeficit + 1 ∧
    D.rootDeficit = D.baseDeficit + D.outsideTopology + D.extraCusps ∧
    D.deficit ≤ D.rootDeficit ∧
    (∀ r : ℤ, r ≤ D.deficit → r - D.baseDeficit ≤ D.outsideTopology + D.extraCusps) := by
  classical
  have hstable (i : Fin D.blocks) : i ∈ D.stableVertices ↔ 1 ≤ D.topologicalIndex i := by
    simp [stableVertices]
  have hone (i : Fin D.blocks) : i ∈ D.oneLeaves ↔ D.genus i = 0 ∧ D.degree i = 1 := by
    simp [oneLeaves]
  have htwo (i : Fin D.blocks) : i ∈ D.twoVertices ↔ D.genus i = 0 ∧ D.degree i = 2 := by
    simp [twoVertices]
  have hroot : D.root ∈ D.stableVertices :=
    (hstable D.root).mpr D.root_stable_before_cusps
  have hcard (s : Finset (Fin D.blocks)) :
      (∑ i, if i ∈ s then (1 : ℤ) else 0) = (s.card : ℤ) := by simp
  have hfilter (s : Finset (Fin D.blocks)) (f : Fin D.blocks → ℤ) :
      (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by simp
  have hindex (i : Fin D.blocks) :
      (if i ∈ D.stableVertices then D.topologicalIndex i else 0) =
        D.topologicalIndex i + (if i ∈ D.oneLeaves then 1 else 0) := by
    have hd := D.degree_pos i
    simp only [hstable,hone,topologicalIndex]
    split_ifs <;> omega
  have hpartition (i : Fin D.blocks) :
      (if i ∈ D.stableVertices then (1 : ℤ) else 0) +
        (if i ∈ D.oneLeaves then 1 else 0) +
          (if i ∈ D.twoVertices then 1 else 0) = 1 := by
    have hd := D.degree_pos i
    simp only [hstable,hone,htwo,topologicalIndex]
    split_ifs <;> omega
  have hparts : (D.stableVertices.card : ℤ) + D.oneLeaves.card + D.twoVertices.card =
      D.blocks := by
    have hh := Finset.sum_congr (s₁ := (univ : Finset (Fin D.blocks))) rfl
      (fun i _ => hpartition i)
    simpa only [sum_add_distrib,hcard,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] using hh
  have hsumIndex : (∑ i, D.topologicalIndex i) =
      2 * (D.g : ℤ) - 2 * D.carrierGenus - D.slots := by
    have hslot : (∑ i, (D.degree i : ℤ)) + 2 * D.selfPairs = D.slots := by
      exact_mod_cast D.slot_budget
    simp only [topologicalIndex,sum_add_distrib,sum_sub_distrib,←mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ⊢
    rw [D.genus_budget]
    omega
  have hH : D.H = 2 * (D.g : ℤ) - 2 * D.carrierGenus - D.slots + D.oneLeaves.card := by
    calc
      D.H = ∑ i, if i ∈ D.stableVertices then D.topologicalIndex i else 0 :=
        (hfilter D.stableVertices D.topologicalIndex).symm
      _ = (∑ i, D.topologicalIndex i) + (D.oneLeaves.card : ℤ) := by
        simp_rw [hindex]
        rw [sum_add_distrib,hcard]
      _ = _ := by rw [hsumIndex]
  have hbase : D.baseDeficit = D.deltaTopology + D.baseCusps - 1 := by
    dsimp only [baseDeficit,carrierComplexity,deltaTopology,K,baseCusps]
    omega
  have hdegree (i : Fin D.blocks) :
      (if i ∈ D.oneLeaves then (1 : ℤ) else 0) +
        2 * (if i ∈ D.twoVertices then 1 else 0) +
          (if i ∈ D.stableVertices then 1 else 0) ≤ D.degree i := by
    have hd := D.degree_pos i
    simp only [hstable,hone,htwo,topologicalIndex]
    split_ifs <;> omega
  have hdegrees : (D.oneLeaves.card : ℤ) + 2 * D.twoVertices.card +
      D.stableVertices.card ≤ D.slots := by
    have hh := Finset.sum_le_sum (s := (univ : Finset (Fin D.blocks)))
      (fun i _ => hdegree i)
    simp only [sum_add_distrib,←mul_sum,hcard] at hh
    have hslot : (∑ i, (D.degree i : ℤ)) + 2 * D.selfPairs = D.slots := by
      exact_mod_cast D.slot_budget
    omega
  have hw : (1 : ℤ) ≤ D.stableVertices.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨D.root,hroot⟩
  have htop : 0 ≤ D.deltaTopology := by
    dsimp only [deltaTopology,K]
    omega
  have hcusps (i : Fin D.blocks) :
      (if i = D.root then (D.cusps i : ℤ) else 0) +
        2 * (if i ∈ D.oneLeaves then 1 else 0) +
          (if i ∈ D.twoVertices then 1 else 0) ≤ D.cusps i := by
    have hc := D.component_stable i
    have hd := D.degree_pos i
    have hr := D.root_stable_before_cusps
    simp only [hone,htwo]
    split_ifs <;> subst_vars <;> omega
  have hcuspBound : (D.cusps D.root : ℤ) + 2 * D.oneLeaves.card + D.twoVertices.card ≤
      ∑ i, (D.cusps i : ℤ) := by
    have hh := Finset.sum_le_sum (s := (univ : Finset (Fin D.blocks)))
      (fun i _ => hcusps i)
    simpa only [sum_add_distrib,←mul_sum,hcard,sum_ite_eq',Finset.mem_univ,ite_true] using hh
  have hcuspErase : (∑ i ∈ univ.erase D.root, (D.cusps i : ℤ)) + D.cusps D.root =
      ∑ i, (D.cusps i : ℤ) := sum_erase_add _ _ (mem_univ _)
  have hextra : 0 ≤ D.extraCusps := by
    dsimp only [extraCusps]
    omega
  have houtnon : 0 ≤ D.outsideTopology := by
    apply Finset.sum_nonneg
    intro i hi
    have hs := (mem_filter.mp (mem_of_mem_erase hi)).2
    omega
  have hout : D.outsideTopology = D.K - D.topologicalIndex D.root + 1 := by
    have hh := sum_erase_add D.stableVertices (fun i => D.topologicalIndex i-1) hroot
    have hrhs : (∑ i ∈ D.stableVertices, (D.topologicalIndex i-1)) = D.K := by
      simp only [K,H,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    rw [hrhs] at hh
    change D.outsideTopology + (D.topologicalIndex D.root - 1) = D.K at hh
    omega
  have hcuspTotal : (∑ i, (D.cusps i : ℤ)) + D.carrierCusps = D.n := by
    exact_mod_cast D.cusp_budget
  have hdefroot : D.rootDeficit = D.baseDeficit + D.outsideTopology + D.extraCusps := by
    rw [hbase,hout]
    dsimp only [rootDeficit,fullIndex,deltaTopology,baseCusps,extraCusps]
    omega
  have hmax : D.fullIndex D.root ≤ D.maximalFullIndex :=
    Finset.le_max' _ _ (mem_image.mpr ⟨D.root,mem_univ _,rfl⟩)
  have hdef : D.deficit ≤ D.rootDeficit := by
    dsimp only [deficit,rootDeficit]
    omega
  refine ⟨hH,hbase,htop,hextra,houtnon,?_,hdefroot,hdef,?_⟩
  · omega
  · intro r hr
    omega


end ComplementaryAllocation
end WP.V5.Task2.CriticalMoving
