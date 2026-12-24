import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

/-! Joining the actual consecutive target arc and retained cuff subarc
is a parameterized simple corner loop, with its original deck endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function unitInterval
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel

/-- The exact concatenation of projected embedded first and second arcs
is simple when the only projected contacts are the two joined endpoints. -/
theorem two_projected_arcs_comp_simple_loop
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (π : X → Y) {x y z : X} (P : Path x y) (Q : Path y z)
    (hClose : π z = π x) (hP : Injective (π ∘ P)) (hQ : Injective (π ∘ Q))
    (hMeet : ∀ w ∈ range (π ∘ P), w ∈ range (π ∘ Q) → w = π x ∨ w = π y) :
    InjOn (π ∘ (P.trans Q)) (Ico (0 : I) 1) := by
  let first (s : I) (hs : s.val ≤ 1/2) : I :=
    ⟨2*s.val,(mul_pos_mem_iff zero_lt_two).2 ⟨s.property.1,hs⟩⟩
  let second (s : I) (hs : 1/2 < s.val) : I :=
    ⟨2*s.val-1,two_mul_sub_one_mem_iff.2 ⟨hs.le,s.property.2⟩⟩
  have hRead₀ (s : I) (hs : s.val ≤ 1/2) : (P.trans Q) s = P (first s hs) := by
    simp only [Path.trans_apply,dite_eq_left hs,first]
  have hRead₁ (s : I) (hs : 1/2 < s.val) : (P.trans Q) s = Q (second s hs) := by
    simp only [Path.trans_apply,dite_eq_right hs.not_ge,second]
  have hCross (s t : I) (hs : s.val ≤ 1/2) (ht : 1/2 < t.val) (ht₁ : t.val < 1)
      (h : π (P (first s hs)) = π (Q (second t ht))) : False := by
    have he := hMeet _ (mem_range_self (first s hs)) ⟨second t ht,h.symm⟩
    rcases he with hX | hY
    · have htEnd : second t ht = 1 := hQ (by
        change π (Q (second t ht)) = π (Q 1)
        rw [Q.target,hClose]
        exact h.symm.trans hX)
      have he := congrArg Subtype.val htEnd
      change 2*t.val-1 = 1 at he
      linarith
    · have htStart : second t ht = 0 := hQ (by
        change π (Q (second t ht)) = π (Q 0)
        rw [Q.source]
        exact h.symm.trans hY)
      have he := congrArg Subtype.val htStart
      change 2*t.val-1 = 0 at he
      linarith
  intro s hs t ht he
  change π ((P.trans Q) s) = π ((P.trans Q) t) at he
  by_cases hs' : s.val ≤ 1/2
  · rw [hRead₀ s hs'] at he
    by_cases ht' : t.val ≤ 1/2
    · rw [hRead₀ t ht'] at he
      have h := congrArg Subtype.val (hP he)
      change 2*s.val = 2*t.val at h
      exact Subtype.ext (by linarith)
    · rw [hRead₁ t (lt_of_not_ge ht')] at he
      exact (hCross s t hs' (lt_of_not_ge ht') ht.2 he).elim
  · rw [hRead₁ s (lt_of_not_ge hs')] at he
    by_cases ht' : t.val ≤ 1/2
    · rw [hRead₀ t ht'] at he
      exact (hCross t s ht' (lt_of_not_ge hs') hs.2 he.symm).elim
    · rw [hRead₁ t (lt_of_not_ge ht')] at he
      have h := congrArg Subtype.val (hQ he)
      change 2*s.val-1 = 2*t.val-1 at h
      exact Subtype.ext (by linarith)

/-- The original lifted corner contains the literal two paths with exactly
its deck endpoint, while the actual quotient projection is a simple loop. -/
theorem exists_actual_simple_projected_corner_loop
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {x y z : ℍ} (P : Path x y) (Q : Path y z)
    (hClose : OrbitSurface.projection Γ z = OrbitSurface.projection Γ x)
    (hP : Injective (OrbitSurface.projection Γ ∘ P))
    (hQ : Injective (OrbitSurface.projection Γ ∘ Q))
    (hMeet : ∀ w ∈ range (OrbitSurface.projection Γ ∘ P),
      w ∈ range (OrbitSurface.projection Γ ∘ Q) →
      w = OrbitSurface.projection Γ x ∨ w = OrbitSurface.projection Γ y) :
    let F : C(I,ℍ) := ⟨P.trans Q,(P.trans Q).continuous⟩
    ∃ d : Γ, ∃ hEnd : F 1 = (d : SL(2, ℝ)) • F 0,
      (SubgroupLoops.projectedLoop Γ F d hEnd).Simple := by
  intro F
  obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Γ x z).mp hClose.symm
  have hEnd : F 1 = (d : SL(2, ℝ)) • F 0 := by
    change (P.trans Q) 1 = (d : SL(2, ℝ)) • (P.trans Q) 0
    rw [(P.trans Q).source,(P.trans Q).target]
    exact hd.symm
  exact ⟨d,hEnd,two_projected_arcs_comp_simple_loop (OrbitSurface.projection Γ)
    P Q hClose hP hQ hMeet⟩

end WP.V5.BoundaryRelabelProposal
