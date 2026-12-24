import Papers.WP.Proof.Geometry.ActualCuspCutoff.TriangleChain

/-! Lipschitz gluing on a finite closed face cover, including continuous
paths that meet triangle seams infinitely often. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Metric
open scoped Classical Topology

namespace WP.V5.Spectral.PlanarCutoffs

/-- A finite closed cover of an interval preserves one common local
Lipschitz constant. The rightmost point of the first face is used, so no
finite transversal-crossing or piecewise smoothness assumption is needed. -/
theorem dist_le_of_finite_closed_interval_cover {I Y : Type*} [PseudoMetricSpace Y]
    (U : I → Set ℝ) (f : ℝ → Y) (K : NNReal) (T : Finset I)
    (hU : ∀ i ∈ T, IsClosed (U i)) (hF : ∀ i ∈ T, LipschitzOnWith K f (U i))
    (a b : ℝ) (hab : a ≤ b) (hCover : Icc a b ⊆ ⋃ i ∈ T, U i) :
    dist (f a) (f b) ≤ (K:ℝ)*(b-a) := by
  revert hU hF a b
  refine Finset.strongInductionOn T ?_
  intro T ih hU hF a b hab hCover
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover (show a ∈ Icc a b from ⟨le_rfl,hab⟩))
  obtain ⟨hiT,hai⟩ := mem_iUnion.mp hi
  let M := T.erase i
  let V := ⋃ j ∈ M, U j
  have hV : IsClosed V := isClosed_biUnion_finset (fun j hj =>
    hU j ((Finset.mem_erase.mp hj).2))
  obtain ⟨z,hz,hMax⟩ := (isCompact_Icc.inter_right (hU i hiT)).exists_isMaxOn
    (show (Icc a b ∩ U i).Nonempty from ⟨a,⟨le_rfl,hab⟩,hai⟩) continuous_id.continuousOn
  have hFirst : dist (f a) (f z) ≤ (K:ℝ)*(z-a) := by
    simpa only [Real.dist_eq,abs_sub_comm a z,abs_of_nonneg (sub_nonneg.mpr hz.1.1)]
      using (hF i hiT).dist_le_mul (x:=a) hai (y:=z) hz.2
  by_cases heq : z = b
  · rwa [heq] at hFirst
  have hlt : z < b := lt_of_le_of_ne hz.1.2 heq
  have hAfter : Ioc z b ⊆ V := by
    intro y hy
    have hYa : a ≤ y := hz.1.1.trans hy.1.le
    have hYi : y ∉ U i := fun hyi =>
      (not_lt_of_ge (hMax (show y ∈ Icc a b ∩ U i from ⟨⟨hYa,hy.2⟩,hyi⟩))) hy.1
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover (show y ∈ Icc a b from ⟨hYa,hy.2⟩))
    obtain ⟨hjT,hyj⟩ := mem_iUnion.mp hj
    have hji : j ≠ i := fun h => hYi (h ▸ hyj)
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hji,hjT⟩,hyj⟩⟩
  have hAfterClosed : Icc z b ⊆ V := by
    rw [←closure_Ioc hlt.ne]
    exact closure_minimal hAfter hV
  have hLast := ih M (Finset.erase_ssubset hiT)
    (fun j hj => hU j (Finset.mem_erase.mp hj).2)
    (fun j hj => hF j (Finset.mem_erase.mp hj).2)
    z b hz.1.2 hAfterClosed
  calc
    _ ≤ dist (f a) (f z)+dist (f z) (f b) := dist_triangle _ _ _
    _ ≤ (K:ℝ)*(z-a)+(K:ℝ)*(b-z) := add_le_add hFirst hLast
    _ = _ := by ring

/-- The actual global Lipschitz property follows from per-face bounds
via minimizing segments of the given metric. Every boundary of every
face stays in the same original closed cover. -/
theorem lipschitz_of_finite_closed_geodesic_cover {X Y I : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Fintype I]
    (U : I → Set X) (hU : ∀ i, IsClosed (U i)) (hCover : (⋃ i, U i) = univ)
    (f : X → Y) (K : NNReal) (hLip : ∀ i, LipschitzOnWith K f (U i))
    (hSegment : ∀ x y : X, ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        dist (γ s) (γ t) ≤ dist x y*|s-t|) : LipschitzWith K f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨γ,hγ,h0,h1,hD⟩ := hSegment x y
  let A (i : I) := γ ⁻¹' U i ∩ Icc (0:ℝ) 1
  let K' : NNReal := K*(dist x y).toNNReal
  have hA (i : I) : IsClosed (A i) := ((hU i).preimage hγ).inter isClosed_Icc
  have hAd (i : I) : LipschitzOnWith K' (f ∘ γ) (A i) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h₁ := (hLip i).dist_le_mul (x:=γ s) hs.1 (y:=γ t) ht.1
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hD s hs.2 t ht.2) K.2)
    change dist (f (γ s)) (f (γ t)) ≤ _
    rw [Real.dist_eq]
    simpa only [K',NNReal.coe_mul,Real.coe_toNNReal _ dist_nonneg,mul_assoc] using h₂
  have hCov : Icc (0:ℝ) 1 ⊆ ⋃ i ∈ (Finset.univ : Finset I), A i := by
    intro t ht
    have hg : γ t ∈ ⋃ i, U i := by rw [hCover]; exact mem_univ _
    obtain ⟨i,hi⟩ := mem_iUnion.mp hg
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ _,hi,ht⟩⟩
  have h := dist_le_of_finite_closed_interval_cover A (f ∘ γ) K' Finset.univ
    (fun i _ => hA i) (fun i _ => hAd i) 0 1 zero_le_one hCov
  simpa only [Function.comp_apply,h0,h1,sub_zero,mul_one,K',NNReal.coe_mul,
    Real.coe_toNNReal _ dist_nonneg] using h

end WP.V5.Spectral.PlanarCutoffs
