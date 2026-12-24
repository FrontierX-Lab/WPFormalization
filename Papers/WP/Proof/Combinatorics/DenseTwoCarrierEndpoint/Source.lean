import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Nonleading
import Papers.WP.Proof.Combinatorics.DenseNonleadingEndpoint.Source
import Papers.WP.Proof.Combinatorics.DenseLeadingEndpoint.Sequential
import Papers.WP.Proof.Combinatorics.LeadingLimit.Complete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.DenseTwoCarrier
open Set Filter WP.External WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedLeading WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.LeadingLimit WP.V5.Local.SphereFamily
variable {r q : ℕ}

theorem actual_two_carrier_nonleading_dense_sequential
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hc : U.card=2)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (xs : ℕ → Fin r → ℝ)
    (hbox : ∀i e,xs i e∈Icc (0:ℝ) L0) :
    Tendsto (fun i => (nonleadingKernel (G:=G) S U h d (xs i) (g:=gs i) (n:=ns i)/
      cuspVolume G (gs i) (ns i))/(ns i:ℝ)^2) atTop (𝓝 0) := by
  exact WP.V5.DenseLeading.dense_sequential_transfer
    {x : Fin r → ℝ | ∀e,x e∈Icc (0:ℝ) L0} (fun _ => 0) (fun _ => ⟨le_rfl,hL0⟩)
    (fun g n x => (nonleadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)/(n:ℝ)^2)
    (fun n hn ys hys => actual_two_carrier_nonleading_dense_moving P G S hS U hc hCover h d hRoot
      n hn L0 hL0 ys hys) gs ns hg hd xs hbox

/-- The complete ORIGINAL nonleading kernel is o(n^c), for both c=1,2,
in the actual dense regime and with arbitrary moving physical lengths. -/
theorem actual_nonleading_dense_sequential
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (xs : ℕ → Fin r → ℝ)
    (hbox : ∀i e,xs i e∈Icc (0:ℝ) L0) :
    Tendsto (fun i => (nonleadingKernel (G:=G) S U h d (xs i) (g:=gs i) (n:=ns i)/
      cuspVolume G (gs i) (ns i))/(ns i:ℝ)^U.card) atTop (𝓝 0) := by
  rcases hc with h1|h2
  · simpa only [h1,pow_one] using
      WP.V5.DenseNonleading.actual_nonleading_dense_sequential P G S hS U h1 hCover h d hRoot
        gs ns hg hd L0 hL0 xs hbox
  · simpa only [h2] using actual_two_carrier_nonleading_dense_sequential
      P G S hS U h2 hCover h d hRoot gs ns hg hd L0 hL0 xs hbox

/-- COMPLETE same-G source kernel at the actual integer surface parameters,
with all original genus/cusp allocations and the source n^c normalization.
No fixed-density limit is exchanged with the cusp endpoint. -/
theorem actual_complete_dense_sequential
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (xs : ℕ → Fin r → ℝ)
    (hbox : ∀i e,xs i e∈Icc (0:ℝ) L0) :
    Tendsto (fun i => (jointKernel P G S U h d (gs i) (ns i) (xs i)/
      cuspVolume G (gs i) (ns i))/(ns i:ℝ)^U.card-criticalModel P G S U h d (xs i)) atTop (𝓝 0) := by
  have hl := WP.V5.DenseLeading.actual_leading_dense_sequential P G S hS U hc
    h d hRoot hCover gs ns hg hd L0 hL0 xs hbox
  have hn := actual_nonleading_dense_sequential P G S hS U hc hCover h d hRoot
    gs ns hg hd L0 hL0 xs hbox
  have ht := hl.add hn
  simp only [add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun i => by
    dsimp only
    rw [original_kernel_partition P G S U h d (gs i) (ns i) (xs i)]
    ring)

/-- Actual full c=1,2 critical approximation on the complete original
physical box. One threshold precedes ALL original boundary assignments. -/
theorem actual_complete_dense_uniform
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) :
    TendstoUniformlyOn (fun i (x : Fin r → ℝ) =>
      (jointKernel P G S U h d (gs i) (ns i) x/cuspVolume G (gs i) (ns i))/(ns i:ℝ)^U.card)
      (criticalModel P G S U h d) atTop {x | ∀e,x e∈Icc (0:ℝ) L0} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  by_contra hnot
  let F : ℕ → (Fin r → ℝ) → ℝ := fun i x =>
    (jointKernel P G S U h d (gs i) (ns i) x/cuspVolume G (gs i) (ns i))/(ns i:ℝ)^U.card
  let K : (Fin r → ℝ) → ℝ := criticalModel P G S U h d
  have hbad : ∃ᶠi in atTop, ∃x : Fin r → ℝ, (∀e,x e∈Icc (0:ℝ) L0) ∧ η ≤ |F i x-K x| := by
    simpa only [F,K,not_forall,not_imp,not_lt,exists_prop,Set.mem_ofPred_eq,Real.dist_eq,abs_sub_comm]
      using not_eventually.mp hnot
  have hex : ∀i,∃x : Fin r → ℝ,(∀e,x e∈Icc (0:ℝ) L0) ∧
      ((∃y : Fin r → ℝ,(∀e,y e∈Icc (0:ℝ) L0) ∧ η ≤ |F i y-K y|) → η ≤ |F i x-K x|) := by
    intro i
    by_cases he : ∃y : Fin r → ℝ,(∀e,y e∈Icc (0:ℝ) L0) ∧ η ≤ |F i y-K y|
    · obtain ⟨y,hy,hy'⟩ := he
      exact ⟨y,hy,fun _ => hy'⟩
    · exact ⟨fun _ => 0,fun _ => ⟨le_rfl,hL0⟩,fun he' => (he he').elim⟩
  choose xs hxs hbadxs using hex
  have ht := actual_complete_dense_sequential P G S hS U hc hCover h d hRoot gs ns hg hd L0 hL0 xs hxs
  obtain ⟨i,hi,hi'⟩ := (hbad.and_eventually (Metric.tendsto_nhds.mp ht η hη)).exists
  have hlt : |F i (xs i)-K (xs i)|<η := by
    simpa only [F,K,Real.dist_eq,sub_zero] using hi'
  exact (not_lt_of_ge (hbadxs i hi)) hlt

end WP.V5.DenseTwoCarrier
