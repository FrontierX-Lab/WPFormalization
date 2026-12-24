import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapDisjointMoments
import Papers.WP.Proof.RandomGeometry.GeneralPlanarMixedFactorialCount
import Papers.WP.Proof.RandomGeometry.GeneralPlanarMomentDecomposition

/-! Exact mixed factorial counts of the original score and mark rectangles. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.EndpointWaists
open WP.V5.DenseScales WP.V5.DenseShifts
open scoped BigOperators ENNReal Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    (H : HyperbolicCurveGeometry.{u, v, w} G) {g n r : ℕ}

/-- The primitive caps in a score and mark rectangle, at a common length cutoff. -/
def capRectangleCatalog (X : G.Moduli g n (fun _ => 0)) (L s t a b : ℝ) :
    Finset (H.Primitive g n X) := by
  classical
  exact (H.shortPrimitive X L).filter fun γ =>
    ∃ S : Finset (Fin n), H.planarSide γ = some S ∧
      capScore P g n S.card (H.length γ) ∈ Ioc s t ∧ capMark g n S.card ∈ Ioc a b

lemma mem_capRectangleCatalog (X : G.Moduli g n (fun _ => 0)) (L s t a b : ℝ)
    (γ : H.Primitive g n X) :
    γ ∈ capRectangleCatalog H X L s t a b ↔ H.length γ ≤ L ∧
      ∃ S : Finset (Fin n), H.planarSide γ = some S ∧
        capScore P g n S.card (H.length γ) ∈ Ioc s t ∧ capMark g n S.card ∈ Ioc a b := by
  classical
  simp only [capRectangleCatalog, Finset.mem_filter, H.mem_shortPrimitive]

private lemma cap_score_mem_length_window (hg : 1 ≤ g) (hn : 2 ≤ n)
    (j : Fin r → ℕ) (s t : Fin r → ℝ) (i : Fin r) (d : ℝ) :
    capScore P g n (j i + 2) d ∈ Ioc (s i) (t i) ↔
      d ∈ capStarScoreWindow P g n r j s t i := by
  simp only [capStarScoreWindow, mem_Ioc, ← not_le,
    capScore_le_iff_length_le P hg hn (Nat.le_add_left 2 (j i))]

private lemma capScoreMarkIndices_iff {j : ℕ} (marks : Set ℝ) :
    j ∈ capScoreMarkIndices g n marks ↔ j < n - 1 ∧ capMark g n (j+2) ∈ marks := by
  classical
  simp only [capScoreMarkIndices, Finset.mem_filter, Finset.mem_range]

/-- Globally distinct primitive curves, with one ordered slot for each rectangle. -/
abbrev CapRectangleTuple (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (s t a b : Fin r → ℝ) :=
  {γ : Fin r → H.Primitive g n X // Function.Injective γ ∧
    ∀ i, γ i ∈ capRectangleCatalog H X L (s i) (t i) (a i) (b i)}

abbrev CapTypedRectangleTuple (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (s t a b : Fin r → ℝ) (j : CapStarAllocation g n r a b) :=
  {γ : OrderedGeneralPlanarTuple (H:=H) X (fun i => (j i).val+2) L //
    ∀ i, H.length (γ.val i) ∈ capStarScoreWindow P g n r (fun l => (j l).val) s t i}

private def capRectangleAllocation (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (s t a b : Fin r → ℝ) (γ : CapRectangleTuple H X L s t a b) : CapStarAllocation g n r a b :=
  fun i => ⟨(H.planarLabels (γ.val i)).card - 2, by
    obtain ⟨_, S, hS, _, hmark⟩ :=
      (mem_capRectangleCatalog H X L _ _ _ _ _).mp (γ.property.2 i)
    have hmin := H.planar_stable (γ.val i) S hS
    have hmax : S.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S
    simp only [HyperbolicCurveGeometry.planarLabels, hS, Option.getD_some]
    exact (capScoreMarkIndices_iff _).2 ⟨by omega, by convert hmark using 2; omega⟩⟩

private lemma capRectangleAllocation_card (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (s t a b : Fin r → ℝ) (γ : CapRectangleTuple H X L s t a b) (i : Fin r)
    (S : Finset (Fin n)) (hS : H.planarSide (γ.val i) = some S) :
    (capRectangleAllocation H X L s t a b γ i).val+2 = S.card := by
  have hs := H.planar_stable (γ.val i) S hS
  simp only [capRectangleAllocation, HyperbolicCurveGeometry.planarLabels, hS, Option.getD_some]
  omega

/-- Splitting the actual ordered, globally distinct count by the original cusp
labels gives one copy of each typed length-window tuple. -/
def capRectangleTupleEquiv (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (s t a b : Fin r → ℝ) :
    CapRectangleTuple H X L s t a b ≃
      Σ j : CapStarAllocation g n r a b, CapTypedRectangleTuple H X L s t a b j := by
  let J := capRectangleAllocation H X L s t a b
  let alloc : CapRectangleTuple H X L s t a b →
      Σ j : CapStarAllocation g n r a b, CapTypedRectangleTuple H X L s t a b j := fun γ =>
    ⟨J γ, ⟨⟨γ.val, γ.property.1, fun i => by
          obtain ⟨hL, S, hS, _, _⟩ :=
            (mem_capRectangleCatalog H X L _ _ _ _ _).mp (γ.property.2 i)
          exact (H.mem_shortPlanar X _ L _).2 ⟨hL, S, hS,
            (capRectangleAllocation_card H X L s t a b γ i S hS).symm⟩⟩,
      fun i => by
        obtain ⟨_, S, hS, hscore, _⟩ :=
          (mem_capRectangleCatalog H X L _ _ _ _ _).mp (γ.property.2 i)
        apply (cap_score_mem_length_window hg hn (fun l => (J γ l).val) s t i _).mp
        rwa [capRectangleAllocation_card H X L s t a b γ i S hS]⟩⟩
  let forget : (Σ j : CapStarAllocation g n r a b, CapTypedRectangleTuple H X L s t a b j) →
      CapRectangleTuple H X L s t a b := fun ⟨j, γ⟩ =>
    ⟨γ.val.val, γ.val.property.1, fun i => by
      obtain ⟨hL, S, hS, hc⟩ := (H.mem_shortPlanar X _ L _).mp (γ.val.property.2 i)
      apply (mem_capRectangleCatalog H X L _ _ _ _ _).2
      refine ⟨hL, S, hS, ?_, ?_⟩
      · rw [hc]
        exact (cap_score_mem_length_window hg hn (fun l => (j l).val) s t i _).mpr (γ.property i)
      · rw [hc]
        exact ((capScoreMarkIndices_iff _).1 (j i).property).2⟩
  refine ⟨alloc, forget, fun _ => Subtype.ext rfl, ?_⟩
  rintro ⟨j, γ⟩
  have he : J (forget ⟨j, γ⟩) = j := by
    funext i
    apply Subtype.ext
    obtain ⟨_, S, hS, hc⟩ := (H.mem_shortPlanar X _ L _).mp (γ.val.property.2 i)
    exact Nat.add_right_cancel ((capRectangleAllocation_card H X L s t a b
      (forget ⟨j, γ⟩) i S hS).trans hc)
  apply Sigma.ext he
  have htuple {j₁ j₂ : CapStarAllocation g n r a b} (hj : j₁ = j₂)
      (u : CapTypedRectangleTuple H X L s t a b j₁)
      (v : CapTypedRectangleTuple H X L s t a b j₂)
      (hv : u.val.val = v.val.val) : HEq u v := by
    subst j₂
    exact heq_of_eq (Subtype.ext (Subtype.ext hv))
  exact htuple he _ _ rfl

private instance finite_capTypedRectangleTuple (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (s t a b : Fin r → ℝ) (j : CapStarAllocation g n r a b) :
    Finite (CapTypedRectangleTuple H X L s t a b j) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- The exact allocation expansion of the original ordered count. -/
lemma capRectangleTuple_card (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (s t a b : Fin r → ℝ) :
    Nat.card (CapRectangleTuple H X L s t a b) =
      ∑ j : CapStarAllocation g n r a b,
        generalPlanarWindowCount H X (fun i => (j i).val+2) L
          (capStarScoreWindow P g n r (fun i => (j i).val) s t) := by
  rw [Nat.card_congr (capRectangleTupleEquiv H hg hn X L s t a b), Nat.card_sigma]
  rfl

/-- The exact mixed falling factorial for pairwise disjoint score and mark
rectangles on the same WP sample, expanded into the variable-type counts. -/
theorem original_cap_mixed_factorial_eq_sum {ι : Type*} [Fintype ι]
    (hg : 1 ≤ g) (hn : 2 ≤ n) (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (m : ι → ℕ) (s t a b : ι → ℝ)
    (hdis : Pairwise (fun i j => Disjoint
      (Ioc (s i) (t i) ×ˢ Ioc (a i) (b i)) (Ioc (s j) (t j) ×ˢ Ioc (a j) (b j)))) :
    let R := ∑ i, m i
    let e := mixedSlotsEquiv m
    let s' := fun i => s (e.symm i).1
    let t' := fun i => t (e.symm i).1
    let a' := fun i => a (e.symm i).1
    let b' := fun i => b (e.symm i).1
    (∏ i, (capRectangleCatalog H X L (s i) (t i) (a i) (b i)).card.descFactorial (m i)) =
      ∑ j : CapStarAllocation g n R a' b',
        generalPlanarWindowCount H X (fun i => (j i).val+2) L
          (capStarScoreWindow P g n R (fun i => (j i).val) s' t') := by
  intro R e s' t' a' b'
  let F := fun i => capRectangleCatalog H X L (s i) (t i) (a i) (b i)
  have hF : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro γ hi hj
    obtain ⟨_, S, hS, hsi, hai⟩ := (mem_capRectangleCatalog H X L _ _ _ _ _).1 hi
    obtain ⟨_, U, hU, hsj, haj⟩ := (mem_capRectangleCatalog H X L _ _ _ _ _).1 hj
    have hSU := Option.some.inj (hS.symm.trans hU)
    subst U
    let p : ℝ × ℝ := (capScore P g n S.card (H.length γ), capMark g n S.card)
    have hp : p ∈ Ioc (s i) (t i) ×ˢ Ioc (a i) (b i) := ⟨hsi, hai⟩
    have hq : p ∈ Ioc (s j) (t j) ×ˢ Ioc (a j) (b j) := ⟨hsj, haj⟩
    exact Set.disjoint_left.mp (hdis hij) hp hq
  let eqv : CatalogTuple F m ≃ CapRectangleTuple H X L s' t' a' b' :=
    { toFun := fun γ => ⟨γ.val ∘ e.symm, γ.property.1.comp e.symm.injective, fun i =>
        γ.property.2 (e.symm i)⟩
      invFun := fun γ => ⟨γ.val ∘ e, γ.property.1.comp e.injective, fun i => by
        simpa only [F, s', t', a', b', Equiv.symm_apply_apply, Function.comp_apply] using
          γ.property.2 (e i)⟩
      left_inv := fun γ => Subtype.ext (funext fun i =>
        congrArg γ.val (e.symm_apply_apply i))
      right_inv := fun γ => Subtype.ext (funext fun i =>
        congrArg γ.val (e.apply_symm_apply i)) }
  exact (catalogTuple_card F m hF).symm.trans ((Nat.card_congr eqv).trans
    (capRectangleTuple_card H hg hn X L s' t' a' b'))

variable (T : MulticurveTopology.{u, v, w, z} G H)

/-- The original nonstar block, retaining all ordered types allowed by the
mark windows. -/
def remainderCapRectangleMoment (g n r : ℕ) (s t a b : Fin r → ℝ) : ℝ :=
  ∑ j : CapStarAllocation g n r a b,
    ∫ X : G.Moduli g n (fun _ => 0),
      (generalPlanarRemainderWindowSum T g n r (fun i => (j i).val+2)
        (pantsWindowTest (capStarScoreWindow P g n r (fun i => (j i).val) s t)) X).toReal
      ∂wpProbability G g n

/-- The exact WP factorial moment is the disjoint block plus the nonstar block. -/
theorem original_cap_factorial_moment_decomposition (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (hg : 2 ≤ g) (hn : 2 ≤ n)
    (L : ℝ) (hL : L < 2 * Real.arsinh 1) (s t a b : Fin r → ℝ)
    (hsub : ∀ (j : CapStarAllocation g n r a b) i,
      capStarScoreWindow P g n r (fun l => (j l).val) s t i ⊆ Icc 0 L) :
    (∫ X : G.Moduli g n (fun _ => 0),
      (Nat.card (CapRectangleTuple H X L s t a b) : ℝ) ∂wpProbability G g n) =
      disjointCapRectangleMoment T g n r s t a b +
        remainderCapRectangleMoment H T g n r s t a b := by
  classical
  let k := fun (j : CapStarAllocation g n r a b) i => (j i).val+2
  let J := fun (j : CapStarAllocation g n r a b) =>
    capStarScoreWindow P g n r (fun i => (j i).val) s t
  let _ := wpProbability_isFinite G g n
  have hJ (j : CapStarAllocation g n r a b) (i : Fin r) : MeasurableSet (J j i) := measurableSet_Ioc
  have h1 : 1 ≤ g := by omega
  have hf (j : CapStarAllocation g n r a b) : Integrable
      (fun X : G.Moduli g n (fun _ => 0) => (generalPlanarWindowCount H X (k j) L (J j) : ℝ))
      (wpProbability G g n) :=
    generalPlanarWindowCount_integrable H T C MI h1 (k j) L hL (J j) (hJ j) (hsub j) _
  simp_rw [capRectangleTuple_card H h1 hn, Nat.cast_sum]
  change (∫ X : G.Moduli g n (fun _ => 0), ∑ j, (generalPlanarWindowCount H X (k j) L (J j) : ℝ)
    ∂wpProbability G g n) = _
  rw [integral_finsetSum _ (fun j _ => hf j), disjointCapRectangleMoment,
    remainderCapRectangleMoment, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hk (i : Fin r) : 2 ≤ k j i := by dsimp [k]; omega
  have hgn : (g,n) ≠ (2,0) := by
    intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  rw [generalPlanar_actual_moment_decomposition H T C MI hg (k j) hk hgn L hL (J j) (hJ j) (hsub j)]
  change _ = (∫⁻ X, generalPlanarStarWindowSum T g n r (k j) (pantsWindowTest (J j)) X
    ∂wpProbability G g n).toReal + _
  rw [generalPlanarStar_windows_moment_toReal G H T MI (k j) hg hk hgn (J j) (hJ j)
    (fun i x hx => (hsub j i hx).1)]

/-- Bounded score and mark rectangles lie inside the same short collar window
in the subcubic regime. At this cutoff the primitive catalogs impose precisely
the two rectangle tests, and their factorial moment has the exact orbit split. -/
theorem subcubic_cap_rectangle_moment_decomposition (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (ng : ℕ → ℕ) (hng : DenseGrowth ng)
    (hdense : Tendsto (fun g => (ng g : ℝ) / (g : ℝ)^3) atTop (𝓝 0))
    (W M : ℝ) (s t a b : Fin r → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, s i ≤ t i) (hW : ∀ i, t i ≤ W) (hM : ∀ i, b i ≤ M) :
    let L := fun g => W*M / (denseEpsilon g (ng g) * denseS P g (ng g))
    ∀ᶠ g in atTop,
      (∀ (X : G.Moduli g (ng g) (fun _ => 0)) i (γ : H.Primitive g (ng g) X),
        γ ∈ capRectangleCatalog H X (L g) (s i) (t i) (a i) (b i) ↔
          ∃ S : Finset (Fin (ng g)), H.planarSide γ = some S ∧
            capScore P g (ng g) S.card (H.length γ) ∈ Ioc (s i) (t i) ∧
              capMark g (ng g) S.card ∈ Ioc (a i) (b i)) ∧
      (∫ X : G.Moduli g (ng g) (fun _ => 0),
        (Nat.card (CapRectangleTuple H X (L g) s t a b) : ℝ) ∂wpProbability G g (ng g)) =
        disjointCapRectangleMoment T g (ng g) r s t a b +
          remainderCapRectangleMoment H T g (ng g) r s t a b := by
  intro L
  have hcut : ∀ᶠ g in atTop, L g < 2 * Real.arsinh 1 :=
    (subcubic_physical_waist_zero P ng hng hdense W M).eventually_lt_const
      (mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one))
  filter_upwards [hcut, eventually_ge_atTop (2 : ℕ),
    (dense_cusps_tendsto ng hng).eventually_ge_atTop 2] with g hL hg hn
  have h₁ : 1 ≤ g := by omega
  have hpos := dense_parameters_positive P g (ng g) h₁ hn
  have hε := hpos.2.1
  have hS := hpos.2.2.2.2
  have hbound (i : Fin r) (k : ℕ) (hk : 2 ≤ k) (hm : capMark g (ng g) k ≤ b i) :
      capScoreRadius P g (ng g) k (t i) ≤ L g := by
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hm₀ : 0 ≤ capMark g (ng g) k := by
      unfold capMark
      exact mul_nonneg hε.le (by linarith)
    have ht₀ := (hs i).trans (ht i)
    have hW₀ := ht₀.trans (hW i)
    have hradius : capScoreRadius P g (ng g) k (t i) =
        t i * capMark g (ng g) k / (denseEpsilon g (ng g) * denseS P g (ng g)) := by
      unfold capScoreRadius capMark
      field_simp [hε.ne', hS.ne']
    rw [hradius]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hW i) (hm.trans (hM i)) hm₀ hW₀) (mul_pos hε hS).le
  constructor
  · intro X i γ
    rw [mem_capRectangleCatalog]
    refine ⟨And.right, ?_⟩
    rintro ⟨S, hp, hscore, hmark⟩
    have hk := H.planar_stable γ S hp
    exact ⟨((capScore_le_iff_length_le P h₁ hn hk _ _).mp hscore.2).trans
      (hbound i _ hk hmark.2), S, hp, hscore, hmark⟩
  · apply original_cap_factorial_moment_decomposition H T C MI hg hn (L g) hL s t a b
    intro j i d hd
    have hk : 2 ≤ (j i).val+2 := by omega
    have hkr : (2 : ℝ) ≤ ((j i).val+2 : ℕ) := by exact_mod_cast hk
    have hmark := ((capScoreMarkIndices_iff _).mp (j i).property).2
    have hlo : 0 ≤ capScoreRadius P g (ng g) ((j i).val+2) (s i) :=
      div_nonneg (mul_nonneg (hs i) (by linarith)) hS.le
    exact ⟨hlo.trans hd.1.le, hd.2.trans (hbound i _ hk hmark.2)⟩

end WP.V5.DenseCapCount
