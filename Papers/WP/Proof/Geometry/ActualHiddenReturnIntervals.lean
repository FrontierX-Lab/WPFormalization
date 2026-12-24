import Papers.WP.Proof.Geometry.ActualUnitCuspActiveGeometry

/-! Every other return that meets a first-return interval is entirely
contained in that interval. At either endpoint no projected vertical
self-intersection is possible. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps
open Set Filter HyperbolicCusps HyperbolicMargulis HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups _root_.Topology

def lowerInterval (A : SL(2, ℝ)) := {x : ℝ | 0 < lowerHeight A x}

theorem closure_offset {A : SL(2, ℝ)} (hc : A 1 0 ≠ 0)
    (ht : 2 ≤ |diagonalSum A|) (q : ℝ) (hq : signedOffset A q = 0) :
    q ∈ closure (lowerInterval A) := by
  let s := if 0 ≤ diagonalSum A then (1 : ℝ) else -1
  let f (t : ℝ) := q - s * t / A 1 0
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 q) := by
    have hcont : Continuous f := by unfold f; fun_prop
    simpa [f] using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine mem_closure_of_tendsto hlim ?_
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, t < smallerMultiplier A :=
    (eventually_lt_nhds (smallerMultiplier_pos A)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hi] with t hl hu
  have he : signedOffset A (f t) = t := by
    unfold signedOffset at hq ⊢
    unfold f s
    split_ifs at hq ⊢ <;> field_simp <;> nlinarith
  exact (lowerHeight_pos_iff hc ht _).mpr ((descends_iff_offset A _ hc ht).mpr
    (he.symm ▸ (show t ∈ Ioo 0 (smallerMultiplier A) from ⟨hl, hu⟩)))

theorem offset_at_pole {A : SL(2, ℝ)} (hc : A 1 0 ≠ 0) :
    signedOffset A (returnPole A) = 0 := by
  rw [signedOffset, returnPole, mul_div_cancel₀ _ hc, sub_self, neg_zero, ite_self]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
  (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1)

include hγ hu in
theorem activeWord_closure_dominates (a : Γ) (ha : activeWord Γ a) {x : ℝ}
    (hx : x ∈ closure (lowerInterval a)) (b : Γ) :
    lowerHeight b x ≤ lowerHeight a x := by
  have hc : IsClosed {t | lowerHeight b t ≤ lowerHeight a t} :=
    isClosed_le (continuous_lowerHeight _ (abs_diagonal_ge Γ b))
      (continuous_lowerHeight _ (abs_diagonal_ge Γ a))
  exact closure_minimal
    (fun _ ht => activeWord_dominates Γ γ hγ hu a ha ht b) hc hx

include hγ hu in
theorem activeWord_pole_injective (a : ActiveReturns Γ) :
    verticalInjective Γ (returnPole a.val) := by
  let x := returnPole a.val
  have hc := activeWord_lower_left Γ a
  have ht := abs_diagonal_ge Γ a.val
  have he := offset_at_pole hc
  have hx : x ∈ closure (lowerInterval a.val) := closure_offset hc ht _ he
  have hn : ¬0 < lowerHeight a.val x := by
    unfold x
    rw [lowerHeight_pos_iff hc ht, descends_iff_offset _ _ hc ht, he]
    simp
  intro g hg z hz hgz
  by_contra hf
  have hi : ¬verticalInjective Γ x := fun h => hf (h g hg z hz hgz)
  obtain ⟨w, hw₀, k, hw, hl⟩ := (has_verticalReturn_iff Γ x).mpr hi
  have hck := (unitCusp_shift_bound Γ γ hγ hu (k • w) k⁻¹
    (by rw [inv_smul_smul]; exact hl.ne)).2
  have hs : descends (k⁻¹ : Γ) x := by
    refine ⟨k • w, hw, ?_, ?_⟩
    · change (k⁻¹ • k • w).re = x
      rwa [inv_smul_smul]
    · change (k⁻¹ • k • w).im < (k • w).im
      rwa [inv_smul_smul]
  have hp := (lowerHeight_pos_iff hck (abs_diagonal_ge Γ _) _).mpr hs
  exact hn (hp.trans_le (activeWord_closure_dominates Γ γ hγ hu a.val a.property hx k⁻¹))

include hγ hu in
/-- No crossing of interval endpoints is possible: as the return height
of the active word tends to zero, all competing heights do so too. -/
theorem subset_of_overlap_active {a b : Γ} (ha : activeWord Γ a)
    (hne : (lowerInterval a ∩ lowerInterval b).Nonempty) :
    lowerInterval b ⊆ lowerInterval a := by
  rintro y (hy : 0 < lowerHeight b y)
  obtain ⟨x, hx, hb⟩ := hne
  change 0 < lowerHeight a x at hx
  change 0 < lowerHeight a y
  have hc := continuous_lowerHeight a (abs_diagonal_ge Γ a)
  have hd := continuous_lowerHeight b (abs_diagonal_ge Γ b)
  have hs := lowerHeight_uIcc Γ b hb hy
  obtain ⟨u, hu₀, hmin⟩ :=
    (isCompact_uIcc (a := x) (b := y)).exists_isMinOn ⟨x, left_mem_uIcc⟩ hd.continuousOn
  have hp := hs u hu₀
  by_contra! hn
  have hbound : lowerHeight b u ≤ lowerHeight a x :=
    (hmin left_mem_uIcc).trans (activeWord_dominates Γ γ hγ hu a ha hx b)
  have hmem : lowerHeight b u / 2 ∈ uIcc (lowerHeight a x) (lowerHeight a y) :=
    mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨v, hv, hev⟩ := intermediate_value_uIcc hc.continuousOn hmem
  have hpos : 0 < lowerHeight a v := by rw [hev]; exact half_pos hp
  have hcontra := (hmin hv).trans (activeWord_dominates Γ γ hγ hu a ha hpos b)
  linarith

end WP.Geometry.HyperbolicGaps
