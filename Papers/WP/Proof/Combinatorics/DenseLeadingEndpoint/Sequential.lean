import Papers.WP.Proof.Combinatorics.DenseLeadingEndpoint.Leading
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.DenseLeading
open Set Filter WP.External WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedLeading
open WP.V5.Local.SphereFamily

/-- A genuine dense-sequence transfer: a theorem for every cusp sequence
indexed by its genus also holds along arbitrary diverging genus sequences.
The proof patches retained actual (g,n,x) triples and never replaces their
parameters or assumes compatibility between unrelated sample spaces. -/
theorem dense_sequential_transfer {α : Type} (Z : Set α) (z0 : α) (hz0 : z0∈Z)
    (F : ℕ → ℕ → α → ℝ)
    (hF : ∀ (n : ℕ → ℕ), DenseGrowth n → ∀ (xs : ℕ → α),
      (∀g,xs g∈Z) → Tendsto (fun g => F g (n g) (xs g)) atTop (𝓝 0))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (xs : ℕ → α) (hx : ∀i,xs i∈Z) :
    Tendsto (fun i => F (gs i) (ns i) (xs i)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro js hjs
  obtain ⟨φ,hφ,hG⟩ := strictMono_subseq_of_tendsto_atTop (hg.comp hjs)
  let k : ℕ → ℕ := fun i => js (φ i)
  let G : ℕ → ℕ := fun i => gs (k i)
  have hG' : StrictMono G := hG
  have hk : Tendsto k atTop atTop := hjs.comp hφ.tendsto_atTop
  let N : ℕ → ℕ := fun g => if g∈range G then ns (k (Function.invFun G g)) else g*g
  let X : ℕ → α := fun g => if g∈range G then xs (k (Function.invFun G g)) else z0
  have hN_at : ∀i,N (G i)=ns (k i) := by
    intro i
    simp only [N,ite_eq_left (mem_range_self i),Function.leftInverse_invFun hG'.injective i]
  have hX_at : ∀i,X (G i)=xs (k i) := by
    intro i
    simp only [X,ite_eq_left (mem_range_self i),Function.leftInverse_invFun hG'.injective i]
  have hDense : DenseGrowth N := by
    rw [DenseGrowth,tendsto_atTop]
    intro b
    obtain ⟨I,hI⟩ := eventually_atTop.mp ((hd.comp hk).eventually_ge_atTop b)
    obtain ⟨K,hK⟩ := eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop : Tendsto (fun g:ℕ => (g:ℝ)) atTop atTop).eventually_ge_atTop b)
    filter_upwards [eventually_ge_atTop (G I),eventually_ge_atTop K,
      eventually_ge_atTop (1:ℕ)] with g hgI hgK hg1
    by_cases he : g∈range G
    · obtain ⟨i,rfl⟩ := he
      have hi : I ≤ i := hG'.le_iff_le.mp hgI
      rw [hN_at]
      exact hI i hi
    · have hne : (g:ℝ)≠0 := by exact_mod_cast (show g≠0 by omega)
      simpa only [N,ite_eq_right he,Nat.cast_mul,mul_div_cancel_right₀ _ hne] using hK g hgK
  have hXin : ∀g,X g∈Z := by
    intro g
    by_cases he : g∈range G
    · simpa only [X,ite_eq_left he] using hx (k (Function.invFun G g))
    · simpa only [X,ite_eq_right he] using hz0
  have ht : Tendsto (fun i => F (G i) (N (G i)) (X (G i))) atTop (𝓝 0) :=
    (hF N hDense X hXin).comp hG'.tendsto_atTop
  simp only [hN_at,hX_at] at ht
  exact ⟨φ,ht⟩

/-- Arbitrary diverging-genus actual prelimit critical kernel. The source
allows every dense integer cusp sequence and every moving physical box
assignment, not only genus equal to the sequence index. -/
theorem actual_leading_dense_sequential (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, WP.Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ)
    (hbox : ∀i e,xs i e∈Icc (0:ℝ) L0) :
    Tendsto (fun i =>
      (leadingKernel (G:=G) S U h d (xs i) (g:=gs i) (n:=ns i)/cuspVolume G (gs i) (ns i)) /
        (ns i:ℝ)^U.card - criticalModel P G S U h d (xs i)) atTop (𝓝 0) := by
  exact dense_sequential_transfer {x : Fin r → ℝ | ∀e,x e∈Icc (0:ℝ) L0}
    (fun _ => 0) (fun _ => ⟨le_rfl,hL0⟩)
    (fun g n x => (leadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n) /
      (n:ℝ)^U.card-criticalModel P G S U h d x)
    (fun n hn ys hys => actual_leading_dense_moving P G S hS U hc h d hRoot hCover n hn
      L0 hL0 ys hys) gs ns hg hd xs hbox

/-- Full source quantifier order for arbitrary diverging genus sequences:
one sequence-index threshold precedes all original physical edge lengths
in the complete fixed box. -/
theorem actual_leading_dense_sequential_uniform
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, WP.Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (L0 : ℝ) (hL0 : 0≤L0) :
    TendstoUniformlyOn (fun i (x : Fin r → ℝ) =>
      (leadingKernel (G:=G) S U h d x (g:=gs i) (n:=ns i)/cuspVolume G (gs i) (ns i)) /
        (ns i:ℝ)^U.card) (criticalModel P G S U h d) atTop
      {x | ∀e,x e∈Icc (0:ℝ) L0} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  by_contra hnot
  have hbad : ∃ᶠi in atTop, ∃x : Fin r → ℝ, (∀e,x e∈Icc (0:ℝ) L0) ∧
      η ≤ |(leadingKernel (G:=G) S U h d x (g:=gs i) (n:=ns i)/cuspVolume G (gs i) (ns i)) /
        (ns i:ℝ)^U.card-criticalModel P G S U h d x| := by
    simpa only [not_forall,not_imp,not_lt,exists_prop,Set.mem_ofPred_eq,Real.dist_eq,abs_sub_comm]
      using not_eventually.mp hnot
  have hex : ∀i, ∃x : Fin r → ℝ, (∀e,x e∈Icc (0:ℝ) L0) ∧
      ((∃y : Fin r → ℝ, (∀e,y e∈Icc (0:ℝ) L0) ∧
        η ≤ |(leadingKernel (G:=G) S U h d y (g:=gs i) (n:=ns i)/cuspVolume G (gs i) (ns i)) /
          (ns i:ℝ)^U.card-criticalModel P G S U h d y|) →
        η ≤ |(leadingKernel (G:=G) S U h d x (g:=gs i) (n:=ns i)/cuspVolume G (gs i) (ns i)) /
          (ns i:ℝ)^U.card-criticalModel P G S U h d x|) := by
    intro i
    by_cases he : ∃x : Fin r → ℝ, (∀e,x e∈Icc (0:ℝ) L0) ∧
      η ≤ |(leadingKernel (G:=G) S U h d x (g:=gs i) (n:=ns i)/cuspVolume G (gs i) (ns i)) /
        (ns i:ℝ)^U.card-criticalModel P G S U h d x|
    · obtain ⟨x,hx,hx'⟩ := he
      exact ⟨x,hx,fun _ => hx'⟩
    · exact ⟨fun _ => 0,fun _ => ⟨le_rfl,hL0⟩,fun he' => (he he').elim⟩
  choose xs hxs hxs_bad using hex
  have hclose := Metric.tendsto_nhds.mp
    (actual_leading_dense_sequential P G S hS U hc h d hRoot hCover gs ns hg hd
      L0 hL0 xs hxs) η hη
  obtain ⟨i,hi,hi'⟩ := (hbad.and_eventually hclose).exists
  have hlt : |(leadingKernel (G:=G) S U h d (xs i) (g:=gs i) (n:=ns i)/cuspVolume G (gs i) (ns i)) /
      (ns i:ℝ)^U.card-criticalModel P G S U h d (xs i)| < η := by
    simpa only [Real.dist_eq,sub_zero] using hi'
  exact (not_lt_of_ge (hxs_bad i hi)) hlt

end WP.V5.DenseLeading
