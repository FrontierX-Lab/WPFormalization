import Papers.WP.Proof.Combinatorics.LeadingLimit.Model

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingLimit
open Set Filter WP.External WP.Critical
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingCompact

/-- Complete ORIGINAL leading scalar cut kernel at positive finite density:
the actual same-G kernel/(cuspVolume*n^c) tends to the literal fixed-density
root/cap formula, with arbitrary varying original edge lengths in the full
box. Only the source's normal g→infinity, n/g→lambda>0 is assumed; cusp
divergence, parent saddle/profile limits and compactness are all derived.
This is not a decorated/native carrier or slot-unfolding theorem. -/
theorem actual_leading_kernel_fixed_density (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ) (hbox : ∀ j e, xs j e∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => (WP.V5.Stage1.RootedLeading.leadingKernel (G:=G) S U h d (xs j) (g:=gs j) (n:=ns j)/
      cuspVolume G (gs j) (ns j))/(ns j : ℝ)^U.card-fixedModel P G S U h d lam (xs j)) atTop (𝓝 (0 : ℝ)) := by
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  obtain ⟨a,b,ha,hb,hcompact⟩ := actual_parent_eventual_compact gs ns hg lam hlam hd
  have hcoeff := actual_leading_normalized_varying P G S hS U hc h d hRoot hCover
    gs ns hg hn a b ha hb hcompact L0 hL0 xs hbox
  have hmodel := actual_leading_model_fixed_density P G S hS U hc h d hRoot hCover gs ns hg lam hlam hd L0 hL0 xs hbox
  have ht := hcoeff.add hmodel
  simp only [add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun j => by ring)

end WP.V5.Stage1.LeadingLimit
