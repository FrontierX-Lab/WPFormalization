import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedPantsExtension

/-! Quantitative actual pants refinement keeps every original cuff and
its literal length, including the waist of a positive boundary face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge CompleteFiniteType WP.Geometry.HyperbolicCusps WP.V5.Local.Statements

/-- An original nonempty simple cut of bounded length extends to a true
maximal simple cut, retaining the original classes exactly. -/
theorem exists_actual_bounded_pants_refinement
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {n : ℕ} (hf : OrbitSurface.area Γ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Γ)
    (K : Finset (Classes.Primitive Γ)) (hK : K.Nonempty)
    (hs : ∀ c ∈ K, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ K, ∀ d ∈ K, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (B : ℝ) (hLen : ∀ c ∈ K, Classes.length Γ c ≤ B)
    (hDim : K.card ≤ pantsDimension (completeBorderedGeometry Γ hf).genus n) :
    let r := pantsDimension (completeBorderedGeometry Γ hf).genus n
    let A := (OrbitSurface.area Γ univ).toReal
    ∃ F : Finset (Classes.Primitive Γ), K ⊆ F ∧ F.card = r ∧
      (∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c))) ∧
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) ∧
      ∀ c ∈ F, Classes.length Γ c ≤ (8 : ℝ)^r *
        (A + max 0 B) := by
  classical
  intro r A
  let b (j : ℕ) := (8 : ℝ)^j * (A + max 0 B)
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hM : 0 ≤ max 0 B := le_max_left _ _
  have hBase : B ≤ b 0 := by
    change B ≤ (8 : ℝ)^0 * (A + max 0 B)
    rw [pow_zero,one_mul]
    linarith only [hA,le_max_right 0 B]
  have hGrow (j : ℕ) : 4*(A+b j) ≤ b (j+1) := by
    have h₀ : 1 ≤ (8 : ℝ)^j := one_le_pow₀ (by norm_num)
    have hA' : A ≤ b j := by
      exact (le_add_of_nonneg_right hM).trans
        (le_mul_of_one_le_left (add_nonneg hA hM) h₀)
    unfold b
    rw [pow_succ]
    change 4*(A+(8 : ℝ)^j*(A+max 0 B)) ≤ _
    change A ≤ (8 : ℝ)^j*(A+max 0 B) at hA'
    linarith only [hA']
  have hbMono : Monotone b := by
    intro i j hij
    apply mul_le_mul_of_nonneg_right _ (add_nonneg hA hM)
    exact pow_le_pow_right₀ (by norm_num) hij
  have hBuild (j : ℕ) (hj : K.card + j ≤ r) :
      ∃ F : Finset (Classes.Primitive Γ), K ⊆ F ∧ F.card = K.card+j ∧
        (∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
          (Ico 0 (Classes.length Γ c))) ∧
        (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) ∧
        ∀ c ∈ F, Classes.length Γ c ≤ b j := by
    induction j with
    | zero =>
      exact ⟨K,Finset.Subset.refl _,(Nat.add_zero _).symm,hs,hd,
        fun c hc => (hLen c hc).trans hBase⟩
    | succ j ih =>
      obtain ⟨F,hIncl,hF,hS,hD,hL⟩ := ih (by omega)
      obtain ⟨c,hc,hcL,hcS,hcD⟩ := exists_actual_bounded_cuff_extend_partial_cut Γ hf β F
        (hK.mono hIncl) hS hD (b j) hL
        (show F.card < r by omega)
      refine ⟨insert c F,hIncl.trans (Finset.subset_insert _ _),?_,?_,?_,?_⟩
      · rw [Finset.card_insert_of_notMem hc,hF]
        omega
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hcS
        · exact hS d hd
      · intro d hd e he hne
        rcases Finset.mem_insert.mp hd with hdc | hdF
        · rcases Finset.mem_insert.mp he with hec | heF
          · exact (hne (hdc.trans hec.symm)).elim
          · exact hdc ▸ hcD e heF
        · rcases Finset.mem_insert.mp he with hec | heF
          · exact hec ▸ (hcD d hdF).symm
          · exact hD d hdF e heF hne
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hdF
        · exact hcL.trans (hGrow j)
        · exact (hL d hdF).trans (hbMono (Nat.le_succ j))
  obtain ⟨F,hInc,hF,hS,hD,hL⟩ := hBuild (r-K.card) (by omega)
  exact ⟨F,hInc,by omega,hS,hD,fun c hc => (hL c hc).trans (hbMono (Nat.sub_le _ _))⟩

end WP.Geometry.HyperbolicModel.FiniteCut
