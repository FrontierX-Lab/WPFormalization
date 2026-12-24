import Papers.WP.Proof.Combinatorics.DenseLeadingEndpoint.Candidate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.DenseLeading
open Set Filter WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.RootedLeading
open WP.V5.Local.SphereFamily WP.V5.DenseShifts
variable {r q : ℕ}

/-- The SAME actual leading cusp-labelled cut kernel, normalized by n^c,
converges to the literal xc/Y0 critical kernel on arbitrary moving points
of the full fixed physical box. No fixed-λ asymptotic is substituted. -/
theorem actual_leading_dense_moving (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, WP.Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (n : ℕ → ℕ) (hn : WP.V5.DenseGeometry.DenseGrowth n)
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ)
    (hbox : ∀ g e, xs g e∈Icc (0:ℝ) L0) :
    Tendsto (fun g =>
      (leadingKernel (G:=G) S U h d (xs g) (g:=g) (n:=n g)/cuspVolume G g (n g)) /
        (n g:ℝ)^U.card - criticalModel P G S U h d (xs g)) atTop (𝓝 0) := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have ht := tendsto_finsetSum (leadingCandidates S U h) (fun root hr =>
    actual_candidate_dense_moving P G S hS U hc h d hRoot hCover root hr n hn L0 hL0 xs hbox)
  simp only [Finset.sum_const_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
  rw [leading_kernel_candidate_sum P G S hS U hU h d hCover g (n g) hg (xs g),
    Finset.sum_div,Finset.sum_div,criticalModel,←Finset.sum_sub_distrib]

/-- The actual prelimit critical approximation is uniform on the complete
physical box. In particular the genus threshold is chosen before every
physical boundary assignment in that box. -/
theorem actual_leading_dense_uniform_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, WP.Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (n : ℕ → ℕ) (hn : WP.V5.DenseGeometry.DenseGrowth n)
    (L0 : ℝ) (hL0 : 0≤L0) (η : ℝ) (hη : 0<η) :
    ∀ᶠg in atTop, ∀ x : Fin r → ℝ, (∀e, x e∈Icc (0:ℝ) L0) →
      |(leadingKernel (G:=G) S U h d x (g:=g) (n:=n g)/cuspVolume G g (n g)) /
        (n g:ℝ)^U.card - criticalModel P G S U h d x|≤η := by
  by_contra hnot
  have hbad : ∃ᶠg in atTop, ∃x : Fin r → ℝ, (∀e, x e∈Icc (0:ℝ) L0) ∧
      η < |(leadingKernel (G:=G) S U h d x (g:=g) (n:=n g)/cuspVolume G g (n g)) /
        (n g:ℝ)^U.card - criticalModel P G S U h d x| := by
    simpa only [not_forall,not_imp,not_le,exists_prop] using not_eventually.mp hnot
  have hex : ∀g, ∃x : Fin r → ℝ, (∀e, x e∈Icc (0:ℝ) L0) ∧
      ((∃y : Fin r → ℝ, (∀e, y e∈Icc (0:ℝ) L0) ∧
        η < |(leadingKernel (G:=G) S U h d y (g:=g) (n:=n g)/cuspVolume G g (n g)) /
          (n g:ℝ)^U.card - criticalModel P G S U h d y|) →
        η < |(leadingKernel (G:=G) S U h d x (g:=g) (n:=n g)/cuspVolume G g (n g)) /
          (n g:ℝ)^U.card - criticalModel P G S U h d x|) := by
    intro g
    by_cases he : ∃x : Fin r → ℝ, (∀e, x e∈Icc (0:ℝ) L0) ∧
      η < |(leadingKernel (G:=G) S U h d x (g:=g) (n:=n g)/cuspVolume G g (n g)) /
        (n g:ℝ)^U.card - criticalModel P G S U h d x|
    · obtain ⟨x,hx,hx'⟩ := he
      exact ⟨x,hx,fun _ => hx'⟩
    · exact ⟨fun _ => 0,fun _ => ⟨le_rfl,hL0⟩,fun he' => (he he').elim⟩
  choose xs hxs hxs_bad using hex
  have hclose := Metric.tendsto_nhds.mp
    (actual_leading_dense_moving P G S hS U hc h d hRoot hCover n hn L0 hL0 xs hxs) η hη
  obtain ⟨g,hg,hg'⟩ := (hbad.and_eventually hclose).exists
  have hh : |(leadingKernel (G:=G) S U h d (xs g) (g:=g) (n:=n g)/cuspVolume G g (n g)) /
      (n g:ℝ)^U.card - criticalModel P G S U h d (xs g)| < η := by
    simpa only [Real.dist_eq,sub_zero] using hg'
  exact (not_lt_of_ge hh.le) (hxs_bad g hg)

end WP.V5.DenseLeading
