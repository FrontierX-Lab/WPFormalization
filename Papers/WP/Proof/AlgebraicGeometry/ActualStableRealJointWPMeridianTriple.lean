import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianMarks

/-! Order the three finite punctures and straighten the waist relative to their germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

def triple : Fin 3 → ℂ := ![0, 1/2, 2]

theorem triple_injective : Injective triple := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [triple] at h

theorem triple_small (i : Fin 3) : ‖triple i‖ < 1 ↔ i ≠ 2 := by
  fin_cases i <;> norm_num [triple, norm_div]

theorem triple_avoids (i : Fin 3) : ‖triple i‖ ≠ 1 := by
  fin_cases i <;> norm_num [triple, norm_div]

theorem sort_three (p : Fin 3 → Prop) (hc : Nat.card {i // p i} = 2) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, p i ↔ ‖triple (σ i)‖ < 1 := by
  classical
  let q : Fin 3 → Prop := fun i => i ≠ 2
  have h : Fintype.card {i // p i} = Fintype.card {i // q i} := by
    rw [← Nat.card_eq_fintype_card, hc]
    decide
  let e := Fintype.equivOfCardEq h
  let f : {i // ¬ p i} ≃ {i // ¬ q i} := Fintype.equivOfCardEq
    (by rw [Fintype.card_subtype_compl p, Fintype.card_subtype_compl q, h])
  refine ⟨Equiv.subtypeCongr e f, fun i => ?_⟩
  rw [triple_small]
  by_cases hi : p i
  · have ht : Equiv.subtypeCongr e f i = (e ⟨i,hi⟩).val := by
      simp [Equiv.subtypeCongr,hi]
    rw [ht]
    exact iff_of_true hi (e ⟨i,hi⟩).property
  · have ht : Equiv.subtypeCongr e f i = (f ⟨i,hi⟩).val := by
      simp [Equiv.subtypeCongr,hi]
    rw [ht]
    exact iff_of_false hi (f ⟨i,hi⟩).property

theorem normalized (A : ℂ ≃ₜ ℂ) (p : Fin 3 → ℂ) (hp : Injective p)
    (hA : ∀ i, ‖A.symm (p i)‖ ≠ 1) (hc : Nat.card {i // ‖A.symm (p i)‖ < 1} = 2) :
    ∃ (σ : Equiv.Perm (Fin 3)) (H : ℂ ≃ₜ ℂ) (K : Set ℂ) (ρ : Circle ≃ₜ Circle),
      IsCompact K ∧ EqOn H id Kᶜ ∧ (∀ w : Circle, H (A w) = (ρ w : ℂ)) ∧
      ∀ i, ∀ᶠ z in 𝓝 (p i), H z = triple (σ i) + (z-p i) := by
  obtain ⟨σ, hs⟩ := sort_three (fun i => ‖A.symm (p i)‖ < 1) hc
  obtain ⟨H,K,hK,hH,hS,hm⟩ := round_marks A p (triple ∘ σ) hp
    (triple_injective.comp σ.injective) hA (fun i => triple_avoids (σ i)) hs
  let F := A.trans H
  have he : F '' sphere (0:ℂ) 1 = sphere (0:ℂ) 1 := by
    change (H ∘ A) '' _ = _
    rw [Set.image_comp]
    exact hS
  have hF (z : ℂ) : z ∈ sphere (0 : ℂ) 1 ↔ F z ∈ sphere (0 : ℂ) 1 := by
    exact (F.injective.mem_set_image (s := sphere (0:ℂ) 1) (a := z)).symm.trans
      (by rw [he])
  exact ⟨σ,H,K,F.subtype hF,hK,hH,fun _ => rfl,hm⟩

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
