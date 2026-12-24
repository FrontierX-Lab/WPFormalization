import Papers.WP.Proof.Combinatorics.RootedLeading.Scalar
import Papers.WP.Proof.Combinatorics.RootedNonleading.Expected

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.RootedLeading
open Set MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.CarrierCut

/-- Exact leading actual scalar expectation is its literal original leading
genus/cusp kernel integral. All original labels/genera and the physical
r-edge Jacobian remain; no fibre or slot-symmetry integration is asserted. -/
theorem actual_leading_probability_kernel
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) {g n r q : ℕ}
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hU : U.Nonempty)
    (h d : Fin q → ℕ)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (hn : 1 ≤ n) (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, leadingStatistic T S U h d F X ∂wpProbability G g n)=
      ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        F x*ENNReal.ofReal (leadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)*
          ∏ e, ENNReal.ofReal (x e) := by
  rw [actual_leading_probability_integral T S U h d MI hS hU hCover (by omega) hn F hF]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (WP.RandomGeometry.pants_orthant_measurable r)] with x hx
  rw [actual_leading_class_sum_eq_kernel T S U h d hS hU hlarge x hx]

/-- Exact probability expectation partition of the actual full original
rooted scalar statistic into its leading and nonleading parts. -/
theorem actual_probability_partition
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) {g n r q : ℕ}
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, WP.V5.Stage1.RootedBounds.rootedStatistic T S U h d F X ∂wpProbability G g n)=
      (∫⁻ X, leadingStatistic T S U h d F X ∂wpProbability G g n)+
      (∫⁻ X, subsetStatistic T S U h (nonleadingClassSet T S U h d) F X ∂wpProbability G g n) := by
  calc
    _ = ∫⁻ X, leadingStatistic T S U h d F X+
        subsetStatistic T S U h (nonleadingClassSet T S U h d) F X ∂wpProbability G g n :=
      lintegral_congr (actual_statistic_partition T S U h d F)
    _ = _ := lintegral_add_left
      (subsetStatistic_measurable T S U h (leadingClassSet T S U h d) MI F hF) _

/-- Actual SAME-G original rooted window expectation reduces to the EXACT
leading genus-g kernel with an internally proved O(g^(c-1)) error. This is a
true scalar multicurve reduction across ALL exterior genus/cusp allocations,
not an expected error field or decorated carrier-fibre conclusion. -/
theorem actual_rooted_leading_reduction
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) (a b N : ℝ) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∃ g0 : ℕ, ∀ (g n : ℕ),
      g0≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ)≤N*(g : ℝ) →
      primitiveSaddleX g n∈Icc a b →
      ∀ (I : Fin r → Set ℝ), (∀ f, MeasurableSet (I f)) → (∀ f, I f⊆Icc (0 : ℝ) L0) →
      let lead := ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        pantsWindowTest I x*ENNReal.ofReal (leadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)*
          ∏ e, ENNReal.ofReal (x e)
      lead ≤ (∫⁻ X, WP.V5.Stage1.RootedBounds.rootedStatistic T S U h d (pantsWindowTest I) X ∂wpProbability G g n) ∧
      (∫⁻ X, WP.V5.Stage1.RootedBounds.rootedStatistic T S U h d (pantsWindowTest I) X ∂wpProbability G g n) ≤
        lead+ENNReal.ofReal (C*(g : ℝ)^((U.card : ℤ)-1)*
          (L0^2/2)^(carrierSlots S.emptyCuspData U-(S.emptyCuspData.internalEdges U).card)) := by
  obtain ⟨C,M,hC,hM,g0,ht⟩ := actual_nonleading_window_expectation_bound P G H T MI S hS U hc hCover h d hRoot L0 hL0 a b N ha hb hN
  refine ⟨C,M,hC,hM,max g0 (2*genusDeficit r q U h+(Finset.univ\U).card+16),?_⟩
  intro g n hg ha0 hsize hng hsaddle I hI hbox
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g := (le_max_right _ _).trans hg
  have hnpos : 0<((n-1 : ℕ) : ℝ) := hM.trans_le (hsize.trans (min_le_right _ _))
  have hnNat : 0<n-1 := by exact_mod_cast hnpos
  have hn : 1 ≤ n := by omega
  have hF := pantsWindowTest_measurable I hI
  have hlead := actual_leading_probability_kernel T MI S hS U hU h d hlarge hn hCover (pantsWindowTest I) hF
  have hp := actual_probability_partition T MI (g:=g) (n:=n) S U h d (pantsWindowTest I) hF
  rw [hlead] at hp
  dsimp only
  rw [hp]
  exact ⟨le_self_add,add_le_add le_rfl (ht g n ((le_max_left _ _).trans hg) ha0 hsize hng hsaddle I hI hbox)⟩

end WP.V5.Stage1.RootedLeading
