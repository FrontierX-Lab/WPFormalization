import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedPantsExtension

/-! A single original bounded simple cuff starts a full bounded original
pants cut by successive enlargement in the actual finite-cut components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge CompleteFiniteType
open WP.Geometry.HyperbolicCusps WP.V5.Local.Statements

/-- A bounded seed on an actual cofinite surface gives a cut with the full
physical pants rank and an explicit uniform bound in terms of the actual
area and seed. A zero-dimensional surface uses the empty cut. -/
theorem exists_actual_original_bounded_pants_cut_of_seed
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Γ)
    (bound : ℝ)
    (hSeed : 0 < pantsDimension (completeBorderedGeometry Γ hf).genus n →
      ∃ b : Classes.Primitive Γ, Classes.length Γ b ≤ bound ∧
        InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b).axis)
          (Ico 0 (Classes.length Γ b))) :
    let r := pantsDimension (completeBorderedGeometry Γ hf).genus n
    ∃ F : Finset (Classes.Primitive Γ), F.card = r ∧
      (∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c))) ∧
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) ∧
      ∀ c ∈ F, Classes.length Γ c ≤
        (8 : ℝ)^r * ((OrbitSurface.area Γ univ).toReal + max 0 bound) := by
  classical
  intro r
  let A := (OrbitSurface.area Γ univ).toReal
  let K (k : ℕ) : ℝ := (8 : ℝ)^k * (A + max 0 bound)
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have h₀ : 0 ≤ A + max 0 bound := hA.trans (le_add_of_nonneg_right (le_max_left _ _))
  have hAK (k : ℕ) : A ≤ K k := by
    exact (le_add_of_nonneg_right (le_max_left _ _)).trans
      (le_mul_of_one_le_left h₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)))
  have hK (k : ℕ) : 4*(A+K k) ≤ K (k+1) := by
    change 4*(A+K k) ≤ (8:ℝ)^(k+1)*(A+max 0 bound)
    rw [pow_succ,mul_assoc,mul_comm 8 _,← mul_assoc]
    change 4*(A+K k) ≤ K k*8
    linarith only [hAK k]
  have hMono (k : ℕ) : K k ≤ K (k+1) := by
    have hNN := hA.trans (hAK k)
    exact (show K k ≤ 4*(A+K k) by linarith only [hA,hNN]).trans (hK k)
  by_cases hr : r = 0
  · exact ⟨∅,hr.symm,by simp,by simp,by simp⟩
  obtain ⟨c₀,hc₀,hSimple⟩ := hSeed (Nat.pos_of_ne_zero hr)
  have hInd (k : ℕ) (hk : k < r) :
      ∃ F : Finset (Classes.Primitive Γ), F.card = k+1 ∧
        (∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
          (Ico 0 (Classes.length Γ c))) ∧
        (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) ∧
        ∀ c ∈ F, Classes.length Γ c ≤ K (k+1) := by
    induction k with
    | zero =>
      refine ⟨{c₀},by simp,?_,?_,?_⟩
      · intro c hc
        simpa only [Finset.mem_singleton.mp hc] using hSimple
      · intro c hc d hd hn
        exact (hn ((Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hd).symm)).elim
      · intro c hc
        rw [Finset.mem_singleton.mp hc]
        have hb : bound ≤ K 0 := by
          dsimp [K]
          linarith only [hA,le_max_right 0 bound,le_max_left 0 bound]
        exact (hc₀.trans hb).trans (hMono 0)
    | succ k ih =>
      obtain ⟨F,hF,hS,hD,hL⟩ := ih (Nat.lt_of_succ_lt hk)
      have hF' : F.Nonempty := Finset.card_pos.mp (hF.symm ▸ Nat.succ_pos k)
      obtain ⟨b,hb,hbL,hbS,hbD⟩ := exists_actual_bounded_cuff_extend_partial_cut Γ hf β
        F hF' hS hD (K (k+1)) hL (hF.symm ▸ hk)
      refine ⟨insert b F,by rw [Finset.card_insert_of_notMem hb,hF],?_,?_,?_⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hbS
        · exact hS c hc
      · intro c hc d hd hne
        rcases Finset.mem_insert.mp hc with hce | hcF
        · subst c
          rcases Finset.mem_insert.mp hd with hde | hdF
          · exact (hne hde.symm).elim
          · exact hbD _ hdF
        · rcases Finset.mem_insert.mp hd with hde | hdF
          · subst d
            exact (hbD _ hcF).symm
          · exact hD _ hcF _ hdF hne
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hbL.trans (hK (k+1))
        · exact (hL c hc).trans (hMono (k+1))
  let k := r-1
  have hk : k < r := Nat.sub_lt (Nat.pos_of_ne_zero hr) Nat.one_pos
  have hk' : k+1 = r := Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)
  simpa only [hk'] using hInd k hk

end WP.Geometry.HyperbolicModel.FiniteCut
