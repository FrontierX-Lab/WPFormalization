import Papers.WP.Proof.Combinatorics.DenseNonleadingEndpoint.Nonleading
import Papers.WP.Proof.Combinatorics.DenseLeadingEndpoint.Sequential
import Papers.WP.Proof.Combinatorics.LeadingLimit.Complete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.DenseNonleading
open Set Filter WP.External WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedLeading WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.LeadingLimit WP.V5.Local.SphereFamily
variable {r q : ℕ}

theorem actual_nonleading_dense_sequential
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hc : U.card=1)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (xs : ℕ → Fin r → ℝ)
    (hbox : ∀i e,xs i e∈Icc (0:ℝ) L0) :
    Tendsto (fun i => (nonleadingKernel (G:=G) S U h d (xs i) (g:=gs i) (n:=ns i)/
      cuspVolume G (gs i) (ns i))/(ns i:ℝ)) atTop (𝓝 0) := by
  exact WP.V5.DenseLeading.dense_sequential_transfer
    {x : Fin r → ℝ | ∀e,x e∈Icc (0:ℝ) L0} (fun _ => 0) (fun _ => ⟨le_rfl,hL0⟩)
    (fun g n x => (nonleadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)/(n:ℝ))
    (fun n hn ys hys => actual_nonleading_dense_moving P G S hS U hc hCover h d hRoot
      n hn L0 hL0 ys hys) gs ns hg hd xs hbox

/-- The COMPLETE original one-carrier genus/cusp kernel at the actual
prelimit surface parameters has the critical endpoint limit in n scale.
Every exterior genus and cusp assignment is included, not only leading
candidates. This still does not assert an ambient orbital expectation. -/
theorem actual_complete_one_carrier_dense_sequential
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hc : U.card=1)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (xs : ℕ → Fin r → ℝ)
    (hbox : ∀i e,xs i e∈Icc (0:ℝ) L0) :
    Tendsto (fun i => (jointKernel P G S U h d (gs i) (ns i) (xs i)/
      cuspVolume G (gs i) (ns i))/(ns i:ℝ)-criticalModel P G S U h d (xs i)) atTop (𝓝 0) := by
  have hl := WP.V5.DenseLeading.actual_leading_dense_sequential P G S hS U (Or.inl hc)
    h d hRoot hCover gs ns hg hd L0 hL0 xs hbox
  simp only [hc,pow_one] at hl
  have hn := actual_nonleading_dense_sequential P G S hS U hc hCover h d hRoot
    gs ns hg hd L0 hL0 xs hbox
  have ht := hl.add hn
  simp only [add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun i => by
    dsimp only
    rw [original_kernel_partition P G S U h d (gs i) (ns i) (xs i)]
    ring)

private theorem uniform_of_samples {α : Type} (Z : Set α) (z0 : α) (hz0 : z0∈Z)
    (F : ℕ → α → ℝ) (K : α → ℝ)
    (hF : ∀xs : ℕ → α,(∀i,xs i∈Z) → Tendsto (fun i => F i (xs i)-K (xs i)) atTop (𝓝 0)) :
    TendstoUniformlyOn F K atTop Z := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  by_contra hnot
  have hbad : ∃ᶠi in atTop, ∃x∈Z,η ≤ |F i x-K x| := by
    simpa only [not_forall,not_imp,not_lt,exists_prop,Real.dist_eq,abs_sub_comm]
      using not_eventually.mp hnot
  have hex : ∀i,∃x∈Z,(∃y∈Z,η ≤ |F i y-K y|) → η ≤ |F i x-K x| := by
    intro i
    by_cases he : ∃y∈Z,η ≤ |F i y-K y|
    · obtain ⟨y,hy,hy'⟩ := he
      exact ⟨y,hy,fun _ => hy'⟩
    · exact ⟨z0,hz0,fun he' => (he he').elim⟩
  choose xs hxs hbadxs using hex
  obtain ⟨i,hi,hi'⟩ := (hbad.and_eventually (Metric.tendsto_nhds.mp (hF xs hxs) η hη)).exists
  have hlt : |F i (xs i)-K (xs i)|<η := by
    simpa only [Real.dist_eq,sub_zero] using hi'
  exact (not_lt_of_ge (hbadxs i hi)) hlt

/-- Full uniform endpoint approximation of the COMPLETE actual one-carrier
cut kernel, for arbitrary dense diverging-genus sequences, on every fixed
complete physical box. Its threshold precedes ALL physical assignments. -/
theorem actual_complete_one_carrier_dense_uniform
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hc : U.card=1)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) :
    TendstoUniformlyOn (fun i (x : Fin r → ℝ) =>
      (jointKernel P G S U h d (gs i) (ns i) x/cuspVolume G (gs i) (ns i))/(ns i:ℝ))
      (criticalModel P G S U h d) atTop {x | ∀e,x e∈Icc (0:ℝ) L0} := by
  exact uniform_of_samples _ (fun _ => 0) (fun _ => ⟨le_rfl,hL0⟩) _ _
    (fun xs hxs => actual_complete_one_carrier_dense_sequential P G S hS U hc hCover
      h d hRoot gs ns hg hd L0 hL0 xs hxs)

end WP.V5.DenseNonleading
