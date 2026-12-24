import Papers.WP.Proof.Combinatorics.DenseLeadingEndpoint.Identity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.DenseLeading
open Set Filter WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundedCapRoot
open WP.V5.Stage1.ProfilePower WP.V5.Local.SphereFamily WP.V5.DenseShifts
variable {r q : ℕ}

/-- Actual prelimit leading candidate at n/g→∞, on the entire physical
box with arbitrary moving lengths. This is not the λ→∞ limit of a fixed
λ model. The selected root WP volumes are retained at the moving lengths. -/
theorem actual_candidate_dense_moving (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, WP.Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (root : Fin q) (hr : root∈leadingCandidates S U h)
    (n : ℕ → ℕ) (hn : WP.V5.DenseGeometry.DenseGrowth n)
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ)
    (hbox : ∀ g e, xs g e∈Icc (0:ℝ) L0) :
    Tendsto (fun g =>
      (rootCuspKernel P G S U d (parentGenus root g) (n g) (xs g)/cuspVolume G g (n g)) /
        (n g:ℝ)^U.card -
      criticalAmplitude P G S U h d root (xs g) *
        capProductValue P G (capVertices U root).card (capDegrees S U root)
          (capLengths S U root (xs g)) xCritical) atTop (𝓝 0) := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hdg := candidate_root_degree S hS U hU h hCover root hr
  have hrc : S.degree root=1 ∨ S.degree root=2 := by omega
  have hp := candidate_cap_degrees_one S hS U hU h root hr
  have hp1 : ∀i, 1≤capDegrees S U root i := by intro i;rw [hp i]
  have hp2 : ∀i, capDegrees S U root i≤2 := by intro i;rw [hp i];omega
  have hLs : ∀ g i t, capLengths S U root (xs g) i t∈Icc (0:ℝ) L0 :=
    fun g i t => hbox g _
  have hRs : ∀ g i, physicalLengths S (xs g) root i∈Icc (0:ℝ) L0 :=
    fun g i => hbox g _
  let s : ℤ := ((∑i∈U,d i):ℤ)-(S.degree root:ℤ)
  let Q : ℝ := (2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))
  let C : ℕ → ℝ := fun g => criticalBoundaryProduct (physicalLengths S (xs g) root) *
    capProductValue P G (capVertices U root).card (capDegrees S U root)
      (capLengths S U root (xs g)) xCritical
  let E : ℕ → ℝ := fun g => sourceCapRootError P G (capVertices U root).card
    (capDegrees S U root) (capLengths S U root (xs g)) g (n g) (∑i∈U,d i)
      (S.degree root) (physicalLengths S (xs g) root)
  have hE : Tendsto E atTop (𝓝 0) := source_cap_root_varying_box P G _ _ hp1 hp2
    L0 hL0 _ hLs n hn _ _ hrc _ hRs
  have hz : Tendsto (fun g => primitiveSaddleX g (n g)^s) atTop (𝓝 (xCritical^s)) :=
    ((dense_saddle_tendsto_left n hn).mono_right nhdsWithin_le_nhds).zpow₀ s
      (Or.inl Analysis.xCritical_pos_parameter.ne')
  have hmain := hz.mul hE
  simp only [mul_zero] at hmain
  obtain ⟨V,hV,hCap⟩ := cap_product_value_uniform_bound P G _ _ hp1 hp2 L0 hL0
  obtain ⟨B,hB,hProfile⟩ := boundaryFactor_product_uniform_compact_bound (S.degree root) L0
  have hCBound : ∀ᶠg in atTop, |C g|≤B*V := by
    apply Eventually.of_forall
    intro g
    have hc0 := hCap _ (hLs g) xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩
    have hb0 : 0≤criticalBoundaryProduct (physicalLengths S (xs g) root) :=
      (zero_lt_one.trans_le (one_le_boundaryFactor_product _ _)).le
    rw [abs_of_nonneg (mul_nonneg hb0 hc0.1)]
    exact mul_le_mul (hProfile y₀ ⟨y₀_pos.le,le_rfl⟩ _ (hRs g)) hc0.2 hc0.1
      (zero_le_one.trans hB)
  have hzd : Tendsto (fun g => primitiveSaddleX g (n g)^s-xCritical^s) atTop (𝓝 0) := by
    simpa only [sub_self] using hz.sub_const (xCritical^s)
  have hsmall := bdd_le_mul_tendsto_zero' (B*V) hCBound hzd
  have hsum := hmain.add hsmall
  simp only [add_zero] at hsum
  have hQ : 0<Q := by dsimp only [Q];positivity
  have hRootBound : ∀ᶠg in atTop,
      |Q*rootVolumeProduct P G S U h d (xs g)|≤Q*rootBoxConstant P G S U h d L0 := by
    apply Eventually.of_forall
    intro g
    have hv := actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 (xs g) (hbox g)
    rw [abs_of_nonneg (mul_nonneg hQ.le hv.1)]
    exact mul_le_mul_of_nonneg_left hv.2 hQ.le
  have ht := bdd_le_mul_tendsto_zero' _ hRootBound hsum
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop ((∑i∈U,d i)+2)] with g hg hng
  rw [actual_candidate_dense_identity P G S hS U hc h d hRoot hCover root hr g (n g)
    hg (by omega) (by omega) (xs g) (fun e => (hbox g e).1)]
  dsimp only [criticalAmplitude,criticalBoundaryProduct,C,E,s,Q]
  ring

end WP.V5.DenseLeading
