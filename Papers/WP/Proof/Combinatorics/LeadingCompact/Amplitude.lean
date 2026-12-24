import Papers.WP.Proof.Combinatorics.LeadingCompact.Source
import Papers.WP.Proof.Combinatorics.ProfilePower.RootBox

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingCompact
open Set Filter WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.MovingRoot
open WP.V5.Stage1.ProfilePower
variable {r q : ℕ}

/-- A TRUE amplitude bound, internally produced from the actual fixed-root
volumes, the full physical box and the compact saddle interval. The common
bound precedes ALL original candidates and g,n, with no supplied supremum. -/
theorem actual_source_amplitudes_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (a b : ℝ) (ha : 0<a) (L0 : ℝ) (hL0 : 0≤L0) :
    ∃ B : ℝ, 0<B ∧ ∀ g n : ℕ, primitiveSaddleX g n∈Icc a b →
      ∀ x : Fin r → ℝ, (∀ e, x e∈Icc (0 : ℝ) L0) →
      ∀ root∈leadingCandidates S U h,
        |sourceAmplitude P G S U h d root g n x|≤B*(n : ℝ)^U.card := by
  let s : ℤ := ((∑ i∈U, d i) : ℤ)-(U.card : ℤ)
  have hcont : ContinuousOn (fun x : ℝ => x^s) (Icc a b) :=
    (continuousOn_zpow₀ s).mono (fun x hx => (ha.trans_le hx.1).ne')
  obtain ⟨Z0,hZ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let Z : ℝ := max 1 Z0
  have hZ : 0<Z := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C,hC,hprofile⟩ := boundaryFactor_uniform_compact_bound L0
  let R : ℝ := rootBoxConstant P G S U h d L0+1
  have hR : 0<R := by dsimp only [R];linarith [rootBoxConstant_nonneg P G S U h d L0]
  let Q : ℝ := (2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ))
  have hQ : 0<Q := by dsimp only [Q];positivity
  refine ⟨Z*Q*R*C^U.card,by positivity,?_⟩
  intro g n hx x hbox root hr
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg := candidate_root_degree S hS U hU h hCover root hr
  have hxp : primitiveSaddleX g n^s≤Z :=
    (le_abs_self _).trans ((hZ0 _ hx).trans (le_max_right _ _))
  have hxpos : 0<primitiveSaddleX g n := ha.trans_le hx.1
  have hvol := actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 x hbox
  have hvolR : rootVolumeProduct P G S U h d x≤R := hvol.2.trans (by dsimp only [R];linarith)
  have hY : densityY ((n : ℝ)/(g : ℝ))∈Icc (0 : ℝ) y₀ := by
    have hy := (Analysis.densityY_spec ((n : ℝ)/(g : ℝ)) (by positivity)).1
    exact ⟨hy.1,hy.2.le⟩
  have hpf : parentBoundaryProduct g n (physicalLengths S x root)≤C^U.card := by
    unfold parentBoundaryProduct
    calc
      _ ≤ ∏ _i : Fin (S.degree root), C := Finset.prod_le_prod₀
        (fun i _ => (boundaryFactor_pos _ _).le)
        (fun i _ => hprofile _ hY _ (original_physical_lengths_box S L0 x hbox root i))
      _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hdeg]
  have hpf0 : 0≤parentBoundaryProduct g n (physicalLengths S x root) :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product _ _)).le
  have hfactor : 0≤primitiveSaddleX g n^s*Q*rootVolumeProduct P G S U h d x*
      parentBoundaryProduct g n (physicalLengths S x root) :=
    mul_nonneg (mul_nonneg (mul_nonneg (zpow_pos hxpos _).le hQ.le) hvol.1) hpf0
  have hfactorB : primitiveSaddleX g n^s*Q*rootVolumeProduct P G S U h d x*
      parentBoundaryProduct g n (physicalLengths S x root)≤Z*Q*R*C^U.card := by
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right hxp hQ.le) hvolR hvol.1 (mul_nonneg hZ.le hQ.le))
      hpf hpf0 (by positivity)
  have he : sourceAmplitude P G S U h d root g n x=
      (n : ℝ)^U.card*(primitiveSaddleX g n^s*Q*rootVolumeProduct P G S U h d x*
        parentBoundaryProduct g n (physicalLengths S x root)) := by
    unfold sourceAmplitude
    have hpdeg : (n : ℝ)^(S.degree root)=(n : ℝ)^U.card := congrArg (fun j => (n : ℝ)^j) hdeg
    have hsdeg : (∑ i∈U, (d i : ℤ))-(S.degree root : ℤ)=s := by
      dsimp only [s]
      rw [hdeg]
    rw [hpdeg,hsdeg]
    dsimp only [s,Q]
    ring
  rw [he,abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hfactor)]
  exact (mul_le_mul_of_nonneg_left hfactorB (pow_nonneg (Nat.cast_nonneg _) _)).trans_eq (mul_comm _ _)

end WP.V5.Stage1.LeadingCompact
