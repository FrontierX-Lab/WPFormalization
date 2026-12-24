import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FilledCuspRelabelling

/-! A transposition of two actual cusp centers may be supported in their
same connected open region of the original filled reference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

/-- A compactly supported actual cusp transposition on the specified
connected open set fixes the whole old complement of that set. -/
theorem exists_filled_homeomorph_swapping_centers_in_region
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {n : ℕ} (c : Fin n ≃ ParabolicCuspClass Δ) (i j : Fin n) (hij : i ≠ j)
    (U : Set (FilledPoint Δ)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (hMarks : ∀ k, newPoint Δ (c k) ∈ U ↔ k = i ∨ k = j) :
    ∃ (H : FilledPoint Δ ≃ₜ FilledPoint Δ) (f : OrbitSurface Δ ≃ₜ OrbitSurface Δ)
      (K : Set (FilledPoint Δ)), IsCompact K ∧ K ⊆ U ∧ EqOn H id Kᶜ ∧
      (∀ y, H (oldPoint Δ y) = oldPoint Δ (f y)) ∧
      ∀ k, H (newPoint Δ (c k)) = newPoint Δ (c (Equiv.swap i j k)) := by
  classical
  let a (k : Fin n) := newPoint Δ (c k)
  have ha : Injective a := Sum.inr_injective.comp c.injective
  let A : Fin 2 → FilledPoint Δ := ![a i,a j]
  let B : Fin 2 → FilledPoint Δ := ![a j,a i]
  have hA : Injective A := by
    intro k r h
    fin_cases k <;> fin_cases r
    · rfl
    · exact (hij (ha h)).elim
    · exact (hij ((ha h).symm)).elim
    · rfl
  have hB : Injective B := by
    intro k r h
    fin_cases k <;> fin_cases r
    · rfl
    · exact (hij ((ha h).symm)).elim
    · exact (hij (ha h)).elim
    · rfl
  have hi : a i ∈ U := (hMarks i).mpr (Or.inl rfl)
  have hj : a j ∈ U := (hMarks j).mpr (Or.inr rfl)
  have hAU (k : Fin 2) : A k ∈ U \ (∅ : Set (FilledPoint Δ)) := by
    fin_cases k
    · exact ⟨hi,notMem_empty _⟩
    · exact ⟨hj,notMem_empty _⟩
  have hBU (k : Fin 2) : B k ∈ U \ (∅ : Set (FilledPoint Δ)) := by
    fin_cases k
    · exact ⟨hj,notMem_empty _⟩
    · exact ⟨hi,notMem_empty _⟩
  obtain ⟨H,K,hK,hKU,hFix,hMap⟩ := WP.Topology.SurfaceMarkedPointMotion.exists_homeomorph_matching_marks
    U hU hConn ∅ finite_empty A B hA hB hAU hBU
  have hNew (k : Fin n) : H (a k) = a (Equiv.swap i j k) := by
    by_cases hki : k = i
    · subst k
      rw [Equiv.swap_apply_left]
      exact hMap 0
    by_cases hkj : k = j
    · subst k
      rw [Equiv.swap_apply_right]
      exact hMap 1
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    exact hFix (fun hk => ((hMarks k).mp (hKU hk).1).elim hki hkj)
  have hCenters (z : FilledPoint Δ) : z ∈ AddedCenters Δ ↔ H z ∈ AddedCenters Δ := by
    constructor
    · rintro ⟨r,rfl⟩
      obtain ⟨k,rfl⟩ := c.surjective r
      exact ⟨c (Equiv.swap i j k),(hNew k).symm⟩
    · rintro ⟨r,hr⟩
      obtain ⟨k,rfl⟩ := c.surjective r
      obtain ⟨k,rfl⟩ := (Equiv.swap i j).surjective k
      exact ⟨c k,H.injective ((hNew k).trans hr)⟩
  have hOld (z : FilledPoint Δ) : z ∈ range (oldPoint Δ) ↔ H z ∈ range (oldPoint Δ) := by
    rw [addedCenters_eq_compl_old] at hCenters
    exact not_iff_not.mp (hCenters z)
  let e := (oldPoint_isOpenEmbedding Δ).isEmbedding.toHomeomorph
  let f := (e.trans (H.subtype hOld)).trans e.symm
  refine ⟨H,f,K,hK,fun x hx => (hKU hx).1,hFix,?_,hNew⟩
  intro y
  have h := congrArg Subtype.val (e.apply_symm_apply (H.subtype hOld (e y)))
  exact (show oldPoint Δ (f y) = H (oldPoint Δ y) from h).symm

#print axioms exists_filled_homeomorph_swapping_centers_in_region

end WP.V5.Local.BorderedSource
