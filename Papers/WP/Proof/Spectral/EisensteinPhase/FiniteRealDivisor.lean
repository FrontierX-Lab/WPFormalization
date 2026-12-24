import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! A finite meromorphic divisor on an interval can be enumerated with
its exact multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open scoped Classical

private def sigmaFirstFiber {α : Type*} (k : α → ℕ) (x : α) :
    {b : (Σ a, Fin (k a)) // b.1 = x} ≃ Fin (k x) where
  toFun b := b.property ▸ b.val.2
  invFun i := ⟨⟨x,i⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨a,i⟩,h⟩
    change a = x at h
    subst a
    rfl
  right_inv _ := rfl

theorem finite_real_poles_of_meromorphic_interval (φ : ℂ → ℂ)
    (hMer : MeromorphicOn φ (Complex.ofReal '' Icc (1 / 2 : ℝ) 1))
    (hHalf : AnalyticAt ℂ φ ((1 / 2 : ℝ) : ℂ)) :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      (∀ x : ℝ, 1 / 2 < x → x ≤ 1 →
        MeromorphicAt φ (x : ℂ) ∧
        (meromorphicOrderAt φ (x : ℂ) < 0 ↔ 0 < (Finset.univ.filter fun j => (s j : ℂ) = (x : ℂ)).card) ∧
        (meromorphicOrderAt φ (x : ℂ) < 0 →
          meromorphicOrderAt φ (x : ℂ) =
            ((-((Finset.univ.filter fun j => (s j : ℂ) = (x : ℂ)).card : ℤ)) : WithTop ℤ))) := by
  classical
  let U : Set ℂ := Complex.ofReal '' Icc (1 / 2 : ℝ) 1
  have hU : IsCompact U := isCompact_Icc.image Complex.continuous_ofReal
  let D := MeromorphicOn.divisor φ U
  let T : Set ℝ := {x | D (x : ℂ) < 0}
  have hSupport : Set.MapsTo Complex.ofReal T D.support := by
    intro x hx
    exact ne_of_lt hx
  have hFinite : T.Finite := Set.Finite.of_injOn hSupport Complex.ofReal_injective.injOn
    (D.finiteSupport hU)
  let _ : Fintype T := hFinite.fintype
  let k (x : T) : ℕ := (-(D (x.val : ℂ))).toNat
  let I := Σ x : T, Fin (k x)
  let M := Fintype.card I
  let e := Fintype.equivFin I
  let s (j : Fin M) := (e.symm j).1.val
  have hNeg (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
      x ∈ T ↔ meromorphicOrderAt φ (x : ℂ) < 0 := by
    let o := meromorphicOrderAt φ (x : ℂ)
    change D (x : ℂ) < 0 ↔ o < 0
    rw [show D (x : ℂ) = o.untop₀ from hMer.divisor_apply ⟨x,hx,rfl⟩]
    by_cases hTop : o = ⊤
    · simp only [hTop, WithTop.untop₀_top, lt_irrefl, not_top_lt]
    · have he := WithTop.coe_untop₀_of_ne_top hTop
      exact (show o.untop₀ < 0 ↔ ((o.untop₀ : ℤ) : WithTop ℤ) < (0 : ℤ) from
        WithTop.coe_lt_coe.symm).trans (by rw [he]; rfl)
  have hRange (x : T) : 1 / 2 < x.val ∧ x.val ≤ 1 := by
    obtain ⟨y,hy,hyx⟩ := D.supportWithinDomain (hSupport x.property)
    have hx : x.val ∈ Icc (1 / 2 : ℝ) 1 := Complex.ofReal_injective hyx ▸ hy
    refine ⟨lt_of_le_of_ne hx.1 ?_,hx.2⟩
    intro he
    have hn := (hNeg x.val hx).mp x.property
    rw [← he] at hn
    exact (not_lt_of_ge hHalf.meromorphicOrderAt_nonneg) hn
  have hCounts (x : T) : (Finset.univ.filter fun j => (s j : ℂ) = (x.val : ℂ)).card = k x := by
    let L := {j : Fin M // s j = x.val}
    let J := {b : I // b.1 = x}
    let f : L ≃ J := e.symm.subtypeEquiv (fun _ => Subtype.ext_iff.symm)
    have he : Fintype.card L = k x := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (f.trans (sigmaFirstFiber k x))
    rw [←he,Fintype.card_subtype]
    simp only [Complex.ofReal_inj]
  have hAbsent (x : ℝ) (hx : x ∉ T) : (Finset.univ.filter fun j => (s j : ℂ) = (x : ℂ)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Complex.ofReal_inj]
    intro he
    exact hx (he ▸ (e.symm j).1.property)
  refine ⟨M,s,fun j => hRange (e.symm j).1,?_⟩
  intro x hlo hhi
  have hx : x ∈ Icc (1 / 2 : ℝ) 1 := ⟨hlo.le,hhi⟩
  have hxo : (x : ℂ) ∈ U := ⟨x,hx,rfl⟩
  have hn := hNeg x hx
  refine ⟨hMer _ hxo,?_,?_⟩
  · constructor
    · intro ho
      let a : T := ⟨x,hn.mpr ho⟩
      rw [hCounts a]
      have hz : D (x : ℂ) < 0 := a.property
      change 0 < (-(D (x : ℂ))).toNat
      omega
    · intro hpos
      by_contra ho
      rw [hAbsent x (fun ht => ho (hn.mp ht))] at hpos
      exact (lt_irrefl 0 hpos)
  · intro ho
    let a : T := ⟨x,hn.mpr ho⟩
    have hK : ((k a : ℕ) : ℤ) = -(D (x : ℂ)) := Int.toNat_of_nonneg (neg_nonneg.mpr a.property.le)
    have hK' : -(k a : ℤ) = D (x : ℂ) := by omega
    have hO : meromorphicOrderAt φ (x : ℂ) ≠ ⊤ := by
      intro he
      change meromorphicOrderAt φ (x : ℂ) < 0 at ho
      rw [he] at ho
      exact not_top_lt ho
    rw [hCounts a]
    change meromorphicOrderAt φ (x : ℂ) = ((-(k a : ℤ)) : WithTop ℤ)
    exact (WithTop.coe_untop₀_of_ne_top hO).symm.trans
      (congrArg (fun z : ℤ => (z : WithTop ℤ))
        ((hMer.divisor_apply hxo).symm.trans hK'.symm))

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
