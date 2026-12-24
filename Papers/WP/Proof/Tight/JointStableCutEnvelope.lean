import Papers.WP.Proof.Tight.JointTightGeneratingSeries
import Papers.WP.Proof.Tight.SeparatingExpectationRates
import Papers.WP.Proof.Tight.SeparatingPhysicalKernel
import Papers.WP.Proof.Critical.CutOrbitEnvelope
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Tight.SeparatingActualExpectation
import Papers.WP.Proof.Tight.ConnectedOriginal
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutVolumeBound
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

/-! The original WP separating count before imposing tightness. Each component
must remain stable after its original cusp labels are forgotten. Ordinary
Mirzakhani integration applies on this larger set of ordered tuples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.TightSeparating.RawCuts

open Set Filter Finset PositiveConvolution MeasureTheory External TightMoments
open Critical Critical.CutGraphOrbits
open scoped _root_.Topology BigOperators ENNReal

variable (P : PsiTheory) {g n k Q : ℕ}

/-- The ordinary product of physical cusp volumes with all original labels
retained in the assignment. -/
def weight (S : CutSkeleton k Q) (b : (Fin Q → ℕ) × (Fin n → Fin Q)) : ℝ :=
  ∏ i, volumeModel P (b.1 i) (cutCuspHistogram b.2 i + S.degree i)

/-- No root or transform of tight volumes is required for these coefficients. -/
theorem ordinary_cusp_product (S : CutSkeleton k Q)
    (a : Fin Q → ℕ) (hp : ∀ i, 1 ≤ S.degree i) (hs : ∀ i, Stable (a i) (S.degree i))
    (n : ℕ) :
    (∑ b : Fin n → Fin Q, weight P S (a, b)) =
      (2 * Real.pi ^ 2) ^ ((∑ i, dimension (a i) (S.degree i)) + n) *
        (n.factorial : ℝ) * realCoeff (cutProductG P a S.degree 0) n := by
  have hloc (b : Fin n → Fin Q) (i : Fin Q) :
      volumeModel P (a i) (cutCuspHistogram b i + S.degree i) =
        (2 * Real.pi ^ 2) ^ (dimension (a i) (S.degree i) + cutCuspHistogram b i) *
          (((cutCuspHistogram b i).factorial : ℝ) *
            realCoeff (momentTightG P (a i) (S.degree i) 0) (cutCuspHistogram b i)) := by
    have he : momentTightG P (a i) (S.degree i) 0 =ᶠ[𝓝 0]
        iteratedDeriv (S.degree i) (Phi P (a i)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Analysis.xCritical_pos_parameter] with z hz
      exact momentTightG_cusps P _ _ (hs i) hz
    have h : realCoeff (momentTightG P (a i) (S.degree i) 0) (cutCuspHistogram b i) =
        realCoeff (iteratedDeriv (S.degree i) (Phi P (a i))) (cutCuspHistogram b i) := by
      rw [realCoeff, realCoeff, WP.coeff, WP.coeff, he.iteratedDeriv_eq]
    have hd : dimension (a i) (cutCuspHistogram b i + S.degree i) =
        dimension (a i) (S.degree i) + cutCuspHistogram b i := by
      have := hs i
      unfold dimension Stable at *
      omega
    rw [h, FixedGenus.derivative_coefficient_volume, hd]
    field_simp
  have hterm (b : Fin n → Fin Q) :
      weight P S (a, b) =
        (2 * Real.pi ^ 2) ^ ((∑ i, dimension (a i) (S.degree i)) + n) *
          (∏ i, ((cutCuspHistogram b i).factorial : ℝ) *
            realCoeff (momentTightG P (a i) (S.degree i) 0) (cutCuspHistogram b i)) := by
    unfold weight
    simp only [hloc]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.sum_add_distrib, cutCuspHistogram_sum]
  simp_rw [hterm]
  rw [← mul_sum, mul_assoc _ (n.factorial : ℝ),
    ← cut_product_labeled_coefficients P a S.degree hp hs 0 n]
  rfl

lemma empty_boundary (S : CutSkeleton k Q) (a : Fin Q → ℕ) :
    (S.cutData a (Fin.elim0 : Fin 0 → Fin Q)).boundaryCount = S.degree := by
  funext i
  rw [S.boundaryCount_cuspHistogram]
  simp [cutCuspHistogram]

theorem ordinary_cusp_ratio (S : CutSkeleton k Q)
    (a : Fin Q → ℕ) (hp : ∀ i, 1 ≤ S.degree i) (hs : ∀ i, Stable (a i) (S.degree i))
    (hg : 2 ≤ g) (he : (∑ i, a i) + k + 1 = g + Q) (n : ℕ) :
    (∑ b : Fin n → Fin Q, weight P S (a, b)) / volumeModel P g n =
      (realCoeff (cutProductG P a S.degree 0) n / realCoeff (Phi P g) n) /
        (2 * Real.pi ^ 2) ^ k := by
  let D := S.cutData a (Fin.elim0 : Fin 0 → Fin Q)
  have hs' : ∀ i, Stable (D.genus i) (D.boundaryCount i) := by
    change ∀ i : Fin Q, Stable (a i) (D.boundaryCount i)
    rw [show D.boundaryCount = S.degree from empty_boundary S a]
    exact hs
  have hd := tight_cut_dimension_budget g k D hs' he hg
  rw [show D.boundaryCount = S.degree from empty_boundary S a] at hd
  change (∑ i : Fin Q, dimension (a i) (S.degree i)) + k = dimension g 0 at hd
  have hdim : dimension g n = (∑ i, dimension (a i) (S.degree i)) + n + k := by
    unfold dimension at *
    omega
  rw [ordinary_cusp_product P S a hp hs, unmarked_realCoeff_volume, hdim, pow_add _ _ k,
    div_div_eq_mul_div]
  apply (eq_div_iff (by positivity)).mpr
  ring

section Orbits
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : MulticurveTopology.{u, v, w, z} G H)

/-- A tuple is selected by its ordinary cut. The genus and the number of
incident half-edges determine stability after all original cusps are filled. -/
def Eligible (o : A.Orbit g n k) : Prop :=
  2 ≤ (A.cut o).components ∧
    ∀ c, Stable ((A.cut o).genus c) (CutGraphData.degree (A.cut o) c)

def mass (o : A.Orbit g n k) : ℝ :=
  ∏ c, volumeModel P ((A.cut o).genus c) ((A.cut o).boundaryCount c)

lemma mass_nonneg (hk : 1 ≤ k) (o : A.Orbit g n k) : 0 ≤ mass A o :=
  prod_nonneg fun c _ => (cut_volumeModel_pos P _ _
    (CutGraphData.boundaryCount_pos _ hk (A.cut_connected o) c) (A.cut_stable o c)).le

variable (S : CutSkeleton k Q)

lemma mass_eq (o : Orbits A S (g := g) (n := n)) :
    mass A o.val = weight P S (allocation A S o) := by
  let R := realization A S o
  unfold mass weight
  change _ = ∏ i, volumeModel P (R.genus i) (cutCuspHistogram R.cusps i + S.degree i)
  rw [← Equiv.prod_comp R.vertices (fun i =>
    volumeModel P (R.genus i) (cutCuspHistogram R.cusps i + S.degree i))]
  apply prod_congr rfl
  intro i _
  rw [R.boundaryCount_cuspHistogram, CutSkeleton.Realization.genus, R.vertices.symm_apply_apply]

lemma eligible_stable (o : Orbits A S (g := g) (n := n)) (ho : Eligible A o.val) :
    ∀ i, Stable ((allocation A S o).1 i) (S.degree i) := by
  intro i
  have h := ho.2 ((realization A S o).vertices.symm i)
  rw [(realization A S o).degree_eq, (realization A S o).vertices.apply_symm_apply] at h
  exact h

lemma eligible_degree (o : Orbits A S (g := g) (n := n)) (hk : 1 ≤ k) :
    ∀ i, 1 ≤ S.degree i := by
  intro i
  have h := CutGraphData.degree_pos _ hk (A.cut_connected o.val)
    ((realization A S o).vertices.symm i)
  rwa [(realization A S o).degree_eq, (realization A S o).vertices.apply_symm_apply] at h

def genera (s : Finset (Orbits A S (g := g) (n := n))) : Finset (Fin Q → ℕ) :=
  s.image (fun o => (allocation A S o).1)

lemma genera_spec (s : Finset (Orbits A S (g := g) (n := n)))
    (hs : ∀ o ∈ s, Eligible A o.val) :
    ∀ a ∈ genera A S s, (∀ i, Stable (a i) (S.degree i)) ∧
      (∑ i, complexity (a i) (S.degree i)) = complexity g 0 ∧ (∑ i, a i) + k + 1 = g + Q := by
  intro a ha
  obtain ⟨o, ho, rfl⟩ := mem_image.mp ha
  have hst := eligible_stable A S o (hs o ho)
  have he := allocation_euler A S o
  refine ⟨hst, ?_, he⟩
  let D := S.cutData (allocation A S o).1 (Fin.elim0 : Fin 0 → Fin Q)
  have hb : D.boundaryCount = S.degree := empty_boundary S _
  have hD : ∀ c, Stable (D.genus c) (D.boundaryCount c) := by rw [hb]; exact hst
  have h := CutGraphData.sum_complexity D hD he
  rw [hb] at h
  exact h

/-- Assignment injection retains all cusp labels, including those in
equal-volume components related by graph automorphisms. -/
lemma mass_sum_le (s : Finset (Orbits A S (g := g) (n := n)))
    (hs : ∀ o ∈ s, Eligible A o.val) (hp : ∀ i, 1 ≤ S.degree i) :
    (∑ o ∈ s, mass A o.val) ≤ ∑ a ∈ genera A S s, ∑ b : Fin n → Fin Q, weight P S (a, b) := by
  classical
  rw [← sum_product _ _ (weight P S)]
  apply sum_le_sum_of_injOn (allocation A S) (allocation_injective A S).injOn
  · intro q hq
    obtain ⟨o, ho, rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_image_of_mem _ ho, mem_univ _⟩
  · exact fun o _ => (mass_eq A S o).le
  · intro q hq _
    apply prod_nonneg
    intro i _
    have hst := (genera_spec A S s hs q.1 (mem_product.mp hq).1).1 i
    exact (cut_volumeModel_pos P _ _ (by have := hp i; omega)
      (by unfold Stable at *; omega)).le

end Orbits

/-- Transfer just for the origin in all length coordinates. -/
def CuspTransfer (g n : ℕ) (s K : ℝ) : Prop :=
  ∀ Q : ℕ, ∀ a p : Fin Q → ℕ,
    (∀ i, 1 ≤ p i) → (∀ i, Stable (a i) (p i)) →
    (∑ i, complexity (a i) (p i)) = complexity g 0 →
    realCoeff (cutProductG P a p 0) n / realCoeff (Phi P g) n ≤
      K * ((cutProductG P a p 0 s).re / markedF P g 0 s)

theorem cusp_transfer_large :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n ≥ N,
      ∃ s ∈ Ioo (0 : ℝ) xCritical, CuspTransfer P g n s K := by
  obtain ⟨K, hK, h⟩ := separating_coefficient_transfer_unbounded P
  refine ⟨K, hK, ?_⟩
  by_contra! hn
  choose gg hg nn hn hbad using fun j : ℕ => hn (j + 2)
  have hg2 : ∀ j, 2 ≤ gg j := fun j => by have := hg j; omega
  have hn2 : ∀ j, 2 ≤ nn j := fun j => by have := hn j; omega
  have hgg : Tendsto gg atTop atTop :=
    tendsto_atTop_mono (fun j => by have := hg j; exact le_trans (Nat.le_add_right j 2) this)
      tendsto_id
  have hnn : Tendsto nn atTop atTop :=
    tendsto_atTop_mono (fun j => by have := hn j; exact le_trans (Nat.le_add_right j 2) this)
      tendsto_id
  obtain ⟨j, hj⟩ := (h gg nn hgg hnn hg2 hn2).exists
  exact hbad j _ (TightConnected.connectedSaddle_spec _ _ (hg2 j) (hn2 j)).1
    (fun Q a p hp hs hc => hj Q a p hp hs hc 0)

theorem cusp_transfer_small (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n < M,
      ∃ s ∈ Ioo (0 : ℝ) xCritical, ∃ K ∈ Ioc (0 : ℝ) C, CuspTransfer P g n s K := by
  induction M with
  | zero => exact ⟨1, one_pos, 0, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ M ih =>
    obtain ⟨C, hC, N, hi⟩ := ih
    obtain ⟨K, hK, h⟩ := separating_coefficient_transfer_bounded P M 1 one_pos
    have ht := Analysis.complexity_real_tendsto_atTop 0
    obtain ⟨N', hN⟩ := eventually_atTop.1
      (((ht.eventually_gt_atTop 0).and
        (TightConnected.connected_small_weight_eventually _ ht 1 zero_le_one)).and
          (h id tendsto_id))
    refine ⟨max C K, lt_max_of_lt_left hC, max N N', ?_⟩
    intro g hg n hn
    rcases Nat.lt_succ_iff.mp hn |>.eq_or_lt with rfl | hn
    · obtain ⟨⟨hpos, hx⟩, hT⟩ := hN g (le_of_max_le_right hg)
      exact ⟨_, ⟨div_pos one_pos hpos, hx.2⟩, K, ⟨hK, le_max_right _ _⟩,
        fun Q a p hp hs _ => hT Q a p hp hs 0⟩
    · obtain ⟨s, hs, k, hk, ht⟩ := hi g (le_of_max_le_left hg) n hn
      exact ⟨s, hs, k, ⟨hk.1, hk.2.trans (le_max_left _ _)⟩, ht⟩

/-- A single coefficient constant works for all cusp counts. -/
theorem cusp_transfer_uniform :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      ∃ s ∈ Ioo (0 : ℝ) xCritical, ∃ K ∈ Ioc (0 : ℝ) C, CuspTransfer P g n s K := by
  obtain ⟨K, hK, M, hu⟩ := cusp_transfer_large P
  obtain ⟨C, hC, N, hb⟩ := cusp_transfer_small P M
  refine ⟨max C K, lt_max_of_lt_left hC, max N M, ?_⟩
  intro g hg n
  rcases lt_or_ge n M with hn | hn
  · obtain ⟨s, hs, k, hk, ht⟩ := hb g (le_of_max_le_left hg) n hn
    exact ⟨s, hs, k, ⟨hk.1, hk.2.trans (le_max_left _ _)⟩, ht⟩
  · obtain ⟨s, hs, ht⟩ := hu g (le_of_max_le_right hg) n hn
    exact ⟨s, hs, K, ⟨hK, le_max_right _ _⟩, ht⟩

lemma cutProductG_cusp_real (a p : Fin Q → ℕ) (hs : ∀ i, Stable (a i) (p i))
    (s : ℝ) (hx : s ∈ Ico (0 : ℝ) xCritical) :
    (cutProductG P a p 0 s).re = ∏ i, markedF P (a i) (p i) s := by
  rw [cutProductG_ofReal _ _ _ _ _ hx]
  apply prod_congr rfl
  intro i _
  change tightShiftedPolynomial P (a i) (p i) (inverseY s) 0 = _
  rw [tightShiftedPolynomial_cusps, markedF, Phi_iteratedDeriv_ofReal _ _ _ (hs i) _ hx,
    Complex.ofReal_re]

section Bounds
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : MulticurveTopology.{u, v, w, z} G H)

/-- The original cusp labels are summed using ordinary coefficients, with
the full inverse power of the genus for each additional stable component. -/
theorem mass_fixed_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n Q : ℕ, ∀ S : CutSkeleton k Q,
      ∀ t : Finset (Orbits A S (g := g) (n := n)), (∀ o ∈ t, Eligible A o.val) →
        (∑ o ∈ t, mass A o.val) / volumeModel P g n ≤ C / (g : ℝ) ^ (Q - 1) := by
  obtain ⟨C, hC, N, hs⟩ := separating_amplitude_genus_sum P k
  obtain ⟨B, hB, M, ht⟩ := cusp_transfer_uniform P
  obtain ⟨N', hv⟩ := eventually_atTop.1 (separating_volume_positive_eventually P G)
  refine ⟨B * C, by positivity, max (max N M) (max N' 2), ?_⟩
  intro g hg n Q S t ho
  have hg2 : 2 ≤ g := by omega
  have hgpos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  by_cases h : t = ∅
  · simp only [h, sum_empty, zero_div]
    positivity
  obtain ⟨o, hot⟩ := nonempty_iff_ne_empty.mpr h
  have hc := Fintype.card_congr (realization A S o).vertices
  simp only [Fintype.card_fin] at hc
  have hQ : 2 ≤ Q := (ho o hot).1.trans_eq hc
  have hQk : Q ≤ k + 1 := hc.ge.trans (CutGraph.components_le _ (A.cut_connected o.val))
  have hp := eligible_degree A S o hk
  have hv' := hv g (by omega) n
  rw [Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)] at hv'
  obtain ⟨s, hx, K, hK, hT⟩ := ht g (by omega) n
  have hK0 := hK.1
  have hx' := inverseY_branch s ⟨hx.1.le, hx.2⟩
  have hr := r_pos _ hx'.1
  have hrp : r (inverseY s) ≤ 2 * Real.pi ^ 2 := by
    linarith [Analysis.r_le_pi _ hx'.1, hx'.1.1, sq_nonneg Real.pi]
  have hP : 0 < (2 * Real.pi ^ 2) ^ k := by positivity
  have ha := genera_spec A S t ho
  have hsum := hs g (by omega) Q hQ hQk S.degree hp S.sum_degree (genera A S t)
    (fun a hav => ⟨(ha a hav).1, (ha a hav).2.1, by have := (ha a hav).2.2; omega⟩)
    (inverseY s) hx'.1
  rw [hx'.2] at hsum
  refine (div_le_div_of_nonneg_right (mass_sum_le A S t ho hp) hv'.le).trans ?_
  rw [sum_div]
  calc
    _ ≤ ∑ a ∈ genera A S t, (K * ((∏ i, markedF P (a i) (S.degree i) s) /
        markedF P g 0 s)) / (2 * Real.pi ^ 2) ^ k := by
      apply sum_le_sum
      intro a hav
      rw [ordinary_cusp_ratio P S a hp (ha a hav).1 hg2 (ha a hav).2.2 n,
        ← cutProductG_cusp_real P a S.degree (ha a hav).1 s ⟨hx.1.le, hx.2⟩]
      exact div_le_div_of_nonneg_right (hT _ _ _ hp (ha a hav).1 (ha a hav).2.1) hP.le
    _ = (K / (2 * Real.pi ^ 2) ^ k) * ((∑ a ∈ genera A S t,
        ∏ i, markedF P (a i) (S.degree i) s) / markedF P g 0 s) := by
      rw [← sum_div, ← mul_sum, ← sum_div]
      ring
    _ ≤ (K / (2 * Real.pi ^ 2) ^ k) * (C * r (inverseY s) ^ k / (g : ℝ) ^ (Q - 1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hK.2 hC.le)
        (pow_le_pow_left₀ hr.le hrp k) (by positivity) (by positivity)
      rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_assoc]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hP).mpr h1) (by positivity)

def key (o : A.Orbit g n k) : SkeletonCatalogue k :=
  ⟨⟨(A.cut o).components, Nat.lt_succ_of_le
    (CutGraph.components_le (A.cut o) (A.cut_connected o))⟩, ⟨(A.cut o).edgeVertex⟩⟩

lemma key_realizes (o : A.Orbit g n k) : Nonempty ((key A o).2.Realization (A.cut o)) :=
  ⟨⟨Equiv.refl _, fun _ => false, fun _ _ => rfl⟩⟩

lemma realize_selection (t : Finset (A.Orbit g n k)) (K : SkeletonCatalogue k)
    (ht : ∀ o ∈ t, Eligible A o) (hk : ∀ o ∈ t, key A o = K) :
    ∃ s : Finset (Orbits A K.2 (g := g) (n := n)), (∀ o ∈ s, Eligible A o.val) ∧
      ∑ o ∈ t, mass A o = ∑ o ∈ s, mass A o.val := by
  classical
  let e : {o // o ∈ t} → Orbits A K.2 (g := g) (n := n) := fun o =>
    ⟨o.val, by
      have h := key_realizes A o.val
      rw [hk o.val o.property] at h
      exact h⟩
  have he : Function.Injective e := by
    intro a b h
    have heq := congrArg Subtype.val h
    exact Subtype.ext heq
  refine ⟨t.attach.image e, ?_, ?_⟩
  · intro p hp
    obtain ⟨o, _, rfl⟩ := mem_image.mp hp
    exact ht o.val o.property
  · rw [sum_image (fun _ _ _ _ h => he h)]
    exact (sum_attach t (mass A)).symm

/-- All genuinely separating ordered ordinary orbits with stable filled cuts. -/
def selected (g n k : ℕ) : Finset (A.Orbit g n k) := by
  classical
  exact univ.filter (Eligible A)

@[simp]
lemma mem_selected (o : A.Orbit g n k) : o ∈ selected A g n k ↔ Eligible A o := by
  classical
  simp [selected]

theorem mass_uniform_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      (∑ o ∈ selected A g n k, mass A o) / volumeModel P g n ≤ C / (g : ℝ) := by
  classical
  obtain ⟨C, hC, N, h⟩ := mass_fixed_bound A k hk
  let M := Fintype.card (SkeletonCatalogue k) + 1
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  refine ⟨M * C, by positivity, max N 2, ?_⟩
  intro g hg n
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hg0 : 0 < (g : ℝ) := zero_lt_one.trans_le hg1
  have hK (K : SkeletonCatalogue k) :
      (∑ o ∈ selected A g n k with key A o = K, mass A o) / volumeModel P g n ≤
        C / (g : ℝ) := by
    let t := (selected A g n k).filter fun o => key A o = K
    by_cases he : t = ∅
    · change (∑ o ∈ t, mass A o) / _ ≤ _
      rw [he, sum_empty, zero_div]
      positivity
    have ht : ∀ o ∈ t, Eligible A o := fun o ho => (mem_selected A o).mp (mem_filter.mp ho).1
    have hkey : ∀ o ∈ t, key A o = K := fun _ ho => (mem_filter.mp ho).2
    obtain ⟨o, ho⟩ := nonempty_iff_ne_empty.mpr he
    have hQ : 2 ≤ K.1.val := by rw [← hkey o ho]; exact (ht o ho).1
    obtain ⟨s, hs, hm⟩ := realize_selection A t K ht hkey
    change (∑ o ∈ t, mass A o) / _ ≤ _
    rw [hm]
    exact (h g (by omega) n _ K.2 s hs).trans
      (div_le_div_of_nonneg_left hC.le hg0 (le_self_pow₀ hg1 (by omega)))
  rw [← sum_fiberwise (selected A g n k) (key A) (mass A), sum_div]
  refine (sum_le_sum (s := univ) (fun K _ => hK K)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.le_succ (Fintype.card (SkeletonCatalogue k)))) hC.le) hg0.le

/-- The ordinary count on the original cusp WP measure. The sum runs over
a finite union of actual ordered simple, disjoint multicurve orbits. -/
def ordinary (g n k : ℕ) (L : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ o ∈ selected A g n k, A.orbitSum o (cutLengthTest k L) X

lemma ordinary_measurable (I : MirzakhaniIntegration G H A) (g n k : ℕ) (L : ℝ) :
    Measurable (ordinary A g n k L) :=
  Finset.measurable_fun_sum _ fun o _ => I.orbitSum_measurable o _ (cutLengthTest_measurable k L)

lemma ordinary_mono (g n k : ℕ) {a b : ℝ} (hab : a ≤ b)
    (X : G.Moduli g n (fun _ => 0)) :
    ordinary A g n k a X ≤ ordinary A g n k b X := by
  apply sum_le_sum
  intro o _
  unfold MulticurveTopology.orbitSum
  apply ENNReal.tsum_le_tsum
  intro γ
  let x := fun i => H.length (γ.val i)
  by_cases hx : x ∈ cutLengthBox k a
  · have hy : x ∈ cutLengthBox k b := ⟨hx.1, fun i => (hx.2 i).trans hab⟩
    change cutLengthTest k a x ≤ cutLengthTest k b x
    rw [cutLengthTest, cutLengthTest, indicator_of_mem hx, indicator_of_mem hy]
  · change cutLengthTest k a x ≤ _
    rw [cutLengthTest, indicator_of_notMem hx]
    exact zero_le

lemma volume_product_bound (hk : 1 ≤ k) (o : A.Orbit g n k) (L : ℝ)
    (x : Fin k → ℝ) (hx : x ∈ cutLengthBox k L) :
    (A.cut o).volumeProduct G x ≤ Real.exp (k * L) * mass A o := by
  have hsum : (∑ i, x i) ≤ k * L := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => hx.2 i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum)
    (mass_nonneg A hk o))
  rw [← RandomGeometry.multicurve_boundary_exp_product (A.cut o) x, mass, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
  intro i _
  have hl := RandomGeometry.multicurve_boundaryLengths_nonneg (A.cut o) x hx.1 i
  change wpVolume G _ _ ((A.cut o).boundaryLengths x i) ≤ _
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (A.cut_stable o i) hl]
  exact boundaryVolumeModel_stable_upper P _ _ (A.cut_stable o i)
    (CutGraphData.boundaryCount_pos _ hk (A.cut_connected o) i) _ hl

lemma orbit_integral_bound (I : MirzakhaniIntegration G H A)
    (hg : 3 ≤ g) (hk : 1 ≤ k) (o : A.Orbit g n k) (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ X, A.orbitSum o (cutLengthTest k L) X ∂G.wpMeasure g n (fun _ => 0)) ≤
      ENNReal.ofReal (Real.exp (k * L) * L ^ (2 * k) * mass A o) := by
  rw [I.orbit_integral o (by unfold Stable; omega)
    (by intro h; have := congrArg Prod.fst h; omega)
    (by intro h; have := congrArg Prod.fst h; omega) _ (cutLengthTest_measurable k L)]
  refine (mul_le_mul' (cut_orbit_coefficient_le_one A o) le_rfl).trans ?_
  rw [one_mul, mul_right_comm]
  exact cut_box_integral_envelope k L _ hL
    (mul_nonneg (Real.exp_pos _).le (mass_nonneg A hk o)) _ (volume_product_bound A hk o L)

lemma selected_zero (g n : ℕ) : selected A g n 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro o ho
  have h := ((mem_selected A o).mp ho).1
  have hc := CutGraph.components_le _ (A.cut_connected o)
  omega

/-- One constant works for every cusp count and every physical length.
In particular a slowly increasing physical box is allowed. -/
theorem ordinary_uniform_rate (I : MirzakhaniIntegration G H A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, ∀ L : ℝ, 0 ≤ L →
      (∫⁻ X, ordinary A g n k L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (Real.exp (k * L) * L ^ (2 * k) * (C / (g : ℝ))) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, one_pos, 0, ?_⟩
    intro g hg n L hL
    simp [ordinary, selected_zero]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  obtain ⟨C, hC, N, h⟩ := mass_uniform_bound A k hk1
  obtain ⟨M, hV⟩ := eventually_atTop.1 (separating_volume_positive_eventually P G)
  refine ⟨C, hC, max (max N M) 3, ?_⟩
  intro g hg n L hL
  have hst : Stable g n := by unfold Stable; omega
  have hv := hV g (by omega) n
  have he := Geometry.cuspVolume_eq_volumeModel P G g n hst
  rw [he] at hv
  have hm : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [← he]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hst (by simp))).symm
  let D := Real.exp (k * L) * L ^ (2 * k)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hi : (∫⁻ X, ordinary A g n k L X ∂G.wpMeasure g n (fun _ => 0)) ≤
      ENNReal.ofReal (D * ∑ o ∈ selected A g n k, mass A o) := by
    unfold ordinary
    rw [lintegral_finsetSum _ (fun o _ =>
      I.orbitSum_measurable o _ (cutLengthTest_measurable k L)), mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun o _ => mul_nonneg hD (mass_nonneg A hk1 o))]
    exact sum_le_sum fun o _ => orbit_integral_bound A I (by omega) hk1 o L hL
  rw [wpProbability, lintegral_smul_measure, smul_eq_mul, hm]
  refine (mul_le_mul' le_rfl hi).trans ?_
  rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hv, mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h g (by omega) n) hD)

end Bounds

open TightConnected

/-- Control through a growing physical box, without passing to a density
subsequence. The factor six is chosen to leave a square-root saving. -/
lemma physical_log_bound (k : ℕ) (g L C : ℝ) (hg : 0 < g) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hlog : 6 * k * L ≤ Real.log g) :
    Real.exp (k * L) * L ^ (2 * k) * (C / g) ≤ C / Real.sqrt g := by
  have hpow : L ^ (2 * k) ≤ Real.exp ((2 * (k : ℝ)) * L) := by
    have ht := pow_le_pow_left₀ hL (show L ≤ Real.exp L by linarith [Real.add_one_le_exp L])
      (2 * k)
    rw [← Real.exp_nat_mul] at ht
    push_cast at ht
    exact ht
  have hb : Real.exp (k * L) * L ^ (2 * k) ≤ Real.sqrt g := by
    refine (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hg]
    exact Real.exp_le_exp.mpr (by linarith)
  refine (mul_le_mul_of_nonneg_right hb (div_nonneg hC hg.le)).trans_eq ?_
  have hr := Real.sqrt_pos.mpr hg
  field_simp
  rw [Real.sq_sqrt hg.le, mul_comm]

/-- Physical lengths represented at density t grow at most as the
fourth root of t at the infinite density endpoint. -/
lemma length_fourth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → (tightScale t)⁻¹ ^ 4 ≤ C * (1 + t) := by
  let D := Real.pi ^ 2 / (3 * Real.sqrt 5 * (2 * Real.sqrt y₀))
  have hD : 0 < D := by have := y₀_pos; dsimp [D]; positivity
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℝ)).and
      (Analysis.profileB_critical_equivalence.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))))
  let B := Real.exp (2 * M - Real.log (tightScale 0))
  have hB : 0 < B := Real.exp_pos _
  refine ⟨max (B ^ 4) ((2 * D) ^ 2), lt_max_of_lt_left (by positivity), ?_⟩
  intro t ht
  rcases le_total t M with hm | hm
  · have hb := tightScale_log_comparison t 0 ht le_rfl
    rw [sub_zero, abs_of_nonneg ht, min_eq_right ht, add_zero, div_one] at hb
    have h1 : (tightScale t)⁻¹ ≤ B := by
      rw [← Real.exp_log (inv_pos.mpr (tightScale_pos t ht)), Real.log_inv]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).1])
    exact (pow_le_pow_left₀ (inv_pos.mpr (tightScale_pos t ht)).le h1 4).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right
        (by exact le_trans (pow_nonneg hB.le 4) (le_max_left _ _)) (by linarith)))
  · obtain ⟨ht', h⟩ := hM t hm
    have h1 : profileB t ≤ 2 * D * Real.sqrt t := by
      rw [mul_assoc]
      exact ((div_lt_iff₀ (show 0 < D * Real.sqrt t by positivity)).mp h).le
    have he : (tightScale t)⁻¹ ^ 2 = profileB t := by
      rw [tightScale, inv_div, div_pow, Real.sq_sqrt,
        Analysis.volume_profile_B_physical t ht, Analysis.volumeProfileBPhysical]
      exact mul_nonneg (by norm_num) (r_pos _ (Analysis.densityY_spec _ ht).1).le
    rw [show 4 = 2 * 2 from rfl, pow_mul, he]
    refine (pow_le_pow_left₀ (show 0 ≤ profileB t by rw [← he]; positivity) h1 2).trans ?_
    rw [mul_pow, Real.sq_sqrt ht]
    exact mul_le_mul (le_max_right _ _) (by linarith) ht
      ((sq_nonneg _).trans (le_max_right _ _))

lemma density_box_log (k : ℕ) (L : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g t : ℝ, 1 ≤ g → 0 ≤ t →
      1 + t ≤ δ * Real.log g ^ 4 → 6 * k * (L / tightScale t) ≤ Real.log g := by
  obtain ⟨C, hC, hm⟩ := length_fourth_bound
  let D := (6 * (k : ℝ) * L) ^ 4 * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1 / (1 + D), by positivity, ?_⟩
  intro g t hg ht hh
  apply le_of_pow_le_pow_left₀ (show (4 : ℕ) ≠ 0 by decide) (Real.log_nonneg hg)
  rw [div_eq_mul_inv, ← mul_assoc, mul_pow]
  refine (mul_le_mul_of_nonneg_left (hm t ht) (by positivity :
    0 ≤ (6 * (k : ℝ) * L) ^ 4)).trans ?_
  rw [← mul_assoc]
  change D * (1 + t) ≤ _
  have h : (1 + D) * (1 + t) ≤ Real.log g ^ 4 := by
    rw [div_mul_eq_mul_div, one_mul] at hh
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hh
  linarith

lemma saddle_log (g n k : ℕ) (L δ : ℝ) (hg : 2 ≤ g) (hn : 2 ≤ n)
    (h : ∀ g t : ℝ, 1 ≤ g → 0 ≤ t →
      1 + t ≤ δ * Real.log g ^ 4 → 6 * k * (L / tightScale t) ≤ Real.log g)
    (hd : 1 + 2 * (n : ℝ) / g ≤ δ * Real.log (g : ℝ) ^ 4) :
    6 * k * (L / tightParameterScale (inverseY (connectedSaddle g n))) ≤
      Real.log (g : ℝ) := by
  rw [(connectedSaddle_spec g n hg hn).2.2]
  have hg1 : 1 ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hg0 : 0 < (g : ℝ) := by linarith
  have ha : 0 < 2 * (g : ℝ) - 1 := by linarith
  apply h (g : ℝ) (2 * ((n : ℝ) - 1) / (2 * (g : ℝ) - 1)) hg1
    (div_nonneg (by linarith) ha.le)
  exact le_trans (add_le_add_right
    (div_le_div₀ (by positivity) (by linarith) hg0 (by linarith)) _) hd

section Scales
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : MulticurveTopology.{u, v, w, z} G H)

lemma ordinary_log_uniform (I : MirzakhaniIntegration G H A) (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, ∀ L : ℝ, 0 ≤ L →
      6 * k * L ≤ Real.log (g : ℝ) →
      (∫⁻ X, ordinary A g n k L X ∂wpProbability G g n) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, M, h⟩ := ordinary_uniform_rate A I k
  have ht : Tendsto (fun g : ℕ => C / Real.sqrt (g : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨max (max M N) 1, ?_⟩
  intro g hg n L hL hb
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  exact (h g (by omega) n L hL).trans (ENNReal.ofReal_le_ofReal
    ((physical_log_bound k g L C hg0 hL hC.le hb).trans (hN g (by omega)).le))

theorem ordinary_source_scales (I : MirzakhaniIntegration G H A) (k : ℕ)
    (L : ℝ) (hL : 0 ≤ L) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, 2 ≤ n →
      1 + 2 * (n : ℝ) / g ≤ δ * Real.log (g : ℝ) ^ 4 →
      (∫⁻ X, ordinary A g n k (L / tightParameterScale (inverseY (connectedSaddle g n))) X
        ∂wpProbability G g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        ordinary A g n k (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) X
          ∂wpProbability G g n) atTop (𝓝 0)) := by
  constructor
  · obtain ⟨δ, hδ, h⟩ := density_box_log k L
    refine ⟨δ, hδ, ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := ordinary_log_uniform A I k ε hε
    refine ⟨max N 2, ?_⟩
    intro g hg n hn hd
    have hs := (connectedSaddle_spec g n (by omega) hn).1
    have ha := tightParameterScale_pos _ (inverseY_branch _ ⟨hs.1.le, hs.2⟩).1
    exact hN g (by omega) n _ (div_nonneg hL ha.le)
      (saddle_log g n k L δ (by omega) hn h hd)
  · intro n c hc
    have ht := tight_connected_original_bounded_scale (fun g : ℕ => g) tendsto_id n c hc
    have hr := ht.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    let B := Real.exp (Real.log (tightScale 0) - 2 * n)
    have hB : 0 < B := Real.exp_pos _
    have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (6 * k * (2 * L / B))
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ζ hζ
    by_cases hz : ζ = ∞
    · exact Eventually.of_forall (fun _ => hz.symm ▸ le_top)
    obtain ⟨N, hN⟩ := ordinary_log_uniform A I k ζ.toReal (ENNReal.toReal_pos hζ.ne' hz)
    filter_upwards [hr, hlog, eventually_ge_atTop (max N 2)] with g he hlg hg
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
    have hd : (complexity g 0 : ℝ) = 2 * (g : ℝ) - 2 := by
      unfold complexity
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hd] at he
    have ht' := tightScale_pos ((n : ℝ) / g) (by positivity)
    have hb : B ≤ tightScale ((n : ℝ) / g) := by
      have hb := tightScale_log_comparison ((n : ℝ) / g) 0 (by positivity) le_rfl
      have hx : 0 ≤ (n : ℝ) / g := by positivity
      rw [sub_zero, abs_of_nonneg hx, min_eq_right hx, add_zero, div_one] at hb
      conv_rhs => rw [← Real.exp_log ht']
      have hle := div_le_self (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hg1
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).1])
    have ha := (lt_div_iff₀ ht').mp he
    have hpos : 0 < tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2))) := by linarith
    have hl : L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2))) ≤ 2 * L / B := by
      apply (div_le_div_iff₀ hpos hB).mpr
      nlinarith [mul_le_mul_of_nonneg_left hb hL]
    have hh := hN g (by omega) n _ (div_nonneg hL hpos.le)
      ((mul_le_mul_of_nonneg_left hl (by positivity)).trans hlg)
    rw [ENNReal.ofReal_toReal hz] at hh
    exact hh

end Scales

section Transfer
universe u v w z z'
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : MulticurveTopology.{u, v, w, z} G H)

theorem card_le_ordinary {ι : Type*} [Finite ι] (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (γ : ι → Fin k → H.Primitive g n X) (hinj : Function.Injective γ)
    (hL : ∀ a i, H.length (γ a i) ≤ L)
    (he : ∀ a, ∃ o ∈ selected A g n k, A.orbitMem o X (γ a)) :
    (Nat.card ι : ℝ≥0∞) ≤ ordinary A g n k L X := by
  classical
  choose f hf hm using he
  let J := Σ o : ↥(selected A g n k),
    {δ : Fin k → H.Primitive g n X // A.orbitMem o.val X δ}
  let e : ι → J := fun a => ⟨⟨f a, hf a⟩, ⟨γ a, hm a⟩⟩
  have hi : Function.Injective e := by
    intro a b h
    exact hinj (congrArg (fun p : J => p.2.val) h)
  let F : J → ℝ≥0∞ := fun p => cutLengthTest k L (fun i => H.length (p.2.val i))
  have heq (a : ι) : F (e a) = 1 := by
    change cutLengthTest k L (fun i => H.length (γ a i)) = 1
    rw [cutLengthTest, indicator_of_mem]
    exact ⟨fun i => (H.length_pos _).le, hL a⟩
  let := Fintype.ofFinite ι
  have h := ENNReal.tsum_comp_le_tsum_of_injective hi F
  simp_rw [heq] at h
  rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, mul_one, ENNReal.tsum_sigma'] at h
  rw [Nat.card_eq_fintype_card]
  refine h.trans_eq ?_
  exact tsum_subtype (selected A g n k) (fun o => A.orbitSum o (cutLengthTest k L) X)

/-- The ordinary cut graph after filling exactly the cusp labels. The
incidence of every half-edge and the genus of every component are unchanged. -/
def filled (D : MulticurveCutData n k) : MulticurveCutData 0 k :=
  ⟨D.components, D.genus, Fin.elim0, D.edgeVertex⟩

lemma eligible_of_filled (o : A.Orbit g n k) (D : MulticurveCutData 0 k)
    (hc : 2 ≤ D.components) (hs : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (f : (filled (A.cut o)).Isomorphism D) :
    Eligible A o := by
  have he := Fintype.card_congr f.vertexEquiv
  simp only [Fintype.card_fin] at he
  refine ⟨hc.trans_eq he.symm, ?_⟩
  intro i
  have h := hs (f.vertexEquiv i)
  rw [f.genus_eq, ← f.boundaryCount_eq] at h
  have hb : (filled (A.cut o)).boundaryCount i = CutGraphData.degree (A.cut o) i := by
    rw [CutGraphData.boundaryCount_eq, CutGraphData.cuspCount]
    simp only [Fintype.card_eq_zero, zero_add]
    rfl
  rw [hb] at h
  exact h

open Tight.SpectrumTupleExtensions

variable {T : TightRegions G} {R : TightGeodesicGeometry G T H}
  (B : TightMulticurveTopology.{u, v, w, z'} G T H R)

/-- Only the disjointness and topology of the very same ordered curves
are needed here. No relation between the two integration laws is used. -/
def CutCompatibility (g n k : ℕ) : Prop :=
  ∀ X : TightSurface G g 0 n (fun _ => 0) (fun _ => 0),
    ∀ γ : Fin k → Curve R X, ∀ hg : R.GoodTuple γ, B.Separating γ →
    let δ := fun i => R.cuspPrimitiveEquiv g n X ⟨γ i, (hg.2.1 i).1⟩
    (∀ i j, i ≠ j → A.disjoint (δ i) (δ j)) ∧
    ∀ o : A.Orbit g n k, A.orbitMem o (tightCuspSurface G X) δ →
      ∀ q : B.Orbit g 0 k, B.orbitMem q X γ →
        Nonempty ((filled (A.cut o)).Isomorphism (B.cut q))

theorem separating_le_ordinary (hc : CutCompatibility A B g n k)
    (X : TightSurface G g 0 n (fun _ => 0) (fun _ => 0)) (L : ℝ) :
    (tightSeparatingCount R B k L X : ℝ≥0∞) ≤ ordinary A g n k L (tightCuspSurface G X) := by
  let ι := {γ : Fin k → Curve R X // SeparatingTuple R B X k L γ}
  let : Finite ι := finite_separating_tuples R B X k L
  let δ : ι → Fin k → H.Primitive g n (tightCuspSurface G X) :=
    fun a i => R.cuspPrimitiveEquiv g n X ⟨a.val i, (a.property.1.2.1 i).1⟩
  refine card_le_ordinary A _ _ δ ?_ ?_ ?_
  · intro a b he
    apply Subtype.ext
    funext i
    have h := (R.cuspPrimitiveEquiv g n X).injective (congrFun he i)
    exact congrArg Subtype.val h
  · intro a i
    dsimp [δ]
    rw [R.cuspPrimitive_length]
    exact a.property.2.2 i
  · intro a
    have h := hc X a.val a.property.1 a.property.2.1
    have hi : Function.Injective (δ a) := by
      intro i j he
      have he' := (R.cuspPrimitiveEquiv g n X).injective he
      exact a.property.1.1 (congrArg Subtype.val he')
    have hs : ∀ i, H.simple (δ a i) := fun i =>
      (R.cuspPrimitive_simple g n X _).mpr (a.property.1.2.1 i).2.2.1
    obtain ⟨o, ho, _⟩ := A.orbit_partition _ (δ a) hi hs h.1
    obtain ⟨q, hq, hc⟩ := a.property.2.1
    obtain ⟨f⟩ := h.2 o ho q hq
    exact ⟨o, (mem_selected A o).mpr (eligible_of_filled A o _ hc (B.cut_stable q) f), ho⟩

theorem actual_separating_le_ordinary (hc : CutCompatibility A B g n k)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    (actualTightSeparatingCount R B k L X : ℝ≥0∞) ≤ ordinary A g n k L X := by
  have h := separating_le_ordinary A B hc ((tightCuspMeasurableEquiv G g n).symm X) L
  rw [← tightCuspMeasurableEquiv_apply, MeasurableEquiv.apply_symm_apply] at h
  exact h

end Transfer

open V5.GenuineChildCut
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
local notation "A₀" => actualCanonicalWPMulticurveTopology
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

/-- The unconditional estimate for all stable filled, separating cuts on
the original WP probability space. No tight integration formula enters. -/
theorem joint_ordinary_uniform_rate (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, ∀ L : ℝ, 0 ≤ L →
      (∫⁻ X, ordinary A₀ g n k L X ∂wpProbability jointGeometry g n) ≤
        ENNReal.ofReal (Real.exp (k * L) * L ^ (2 * k) * (C / (g : ℝ))) :=
  ordinary_uniform_rate A₀ actual_joint_wp_cut_source.2.2.2.2.2.1 k

/-- Both source scales, including a growing interval of cusp densities
in the saddle regime. -/
theorem joint_ordinary_source_scales (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, 2 ≤ n →
      1 + 2 * (n : ℝ) / g ≤ δ * Real.log (g : ℝ) ^ 4 →
      (∫⁻ X, ordinary A₀ g n k (L / tightParameterScale (inverseY (connectedSaddle g n))) X
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        ordinary A₀ g n k (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) X
          ∂wpProbability jointGeometry g n) atTop (𝓝 0)) :=
  ordinary_source_scales A₀ actual_joint_wp_cut_source.2.2.2.2.2.1 k L hL

universe z'
variable {T : TightRegions jointGeometry} {R : TightGeodesicGeometry jointGeometry T H₀}
  (B : TightMulticurveTopology.{0, 0, 0, z'} jointGeometry T H₀ R)

/-- The original tight separating count is controlled by the ordinary
ordered count as soon as the two topological descriptions agree. -/
theorem joint_compatible_rate (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, CutCompatibility A₀ B g n k →
      ∀ L : ℝ, 0 ≤ L →
      (∫⁻ X, (actualTightSeparatingCount R B k L X : ℝ≥0∞) ∂wpProbability jointGeometry g n) ≤
        ENNReal.ofReal (Real.exp (k * L) * L ^ (2 * k) * (C / (g : ℝ))) := by
  obtain ⟨C, hC, N, h⟩ := joint_ordinary_uniform_rate k
  exact ⟨C, hC, N, fun g hg n hc L hL =>
    (lintegral_mono (fun X => actual_separating_le_ordinary A₀ B hc X L)).trans (h g hg n L hL)⟩

theorem joint_compatible_source_scales (k : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (hc : ∀ g ≥ 2, ∀ n : ℕ, CutCompatibility A₀ B g n k) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, 2 ≤ n →
      1 + 2 * (n : ℝ) / g ≤ δ * Real.log (g : ℝ) ^ 4 →
      (∫⁻ X, (actualTightSeparatingCount R B k
        (L / tightParameterScale (inverseY (connectedSaddle g n))) X : ℝ≥0∞)
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        (actualTightSeparatingCount R B k
          (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) X : ℝ≥0∞)
          ∂wpProbability jointGeometry g n) atTop (𝓝 0)) := by
  obtain ⟨⟨δ, hδ, hu⟩, hb⟩ := joint_ordinary_source_scales k L hL
  constructor
  · refine ⟨δ, hδ, ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨max N 2, ?_⟩
    intro g hg n hn hd
    refine le_trans ?_ (hN g (by omega) n hn hd)
    exact lintegral_mono fun X => actual_separating_le_ordinary A₀ B (hc g (by omega) n) X _
  · intro n c hpos
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      (ENNReal.tendsto_nhds_zero.mp (hb n c hpos) ε hε)] with g hg he
    refine le_trans ?_ he
    exact lintegral_mono fun X => actual_separating_le_ordinary A₀ B (hc g hg n) X _

end WP.TightSeparating.RawCuts

end
