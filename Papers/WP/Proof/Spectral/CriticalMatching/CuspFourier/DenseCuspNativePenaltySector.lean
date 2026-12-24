import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedRootedShape
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.LengthKernel
import Papers.WP.Proof.Critical.TrueCutExpectation.Catalogue
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus

/-! The Appendix R sector counts are realized by the actual marked
source shapes. Their moments use the same existing scalar orbit kernels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.CompetingCuts WP.V5.DenseGeometry

private def cutIsomorphismAsGluing {n r : ℕ} {D E : MulticurveCutData n r}
    (I : D.Isomorphism E) : D.Gluing (Equiv.refl (Fin r)).toEmbedding E where
  vertexMap := I.vertexEquiv
  vertex_surjective := I.vertexEquiv.surjective
  flip := I.flip
  cusp_eq j := (I.cusp_eq j).symm
  edge_eq i b := by
    change E.edgeVertex (i,b) = I.vertexEquiv (D.edgeVertex (i, if I.flip i then b.rev else b))
    rw [I.edge_eq]
    cases I.flip i <;> simp
  deleted_same_vertex e he := (he ⟨e,rfl⟩).elim
  fiber_connected a b he := I.vertexEquiv.injective he ▸ Relation.ReflTransGen.refl
  genus_euler c := by
    have hPre : Finset.univ.filter (fun a => I.vertexEquiv a = c) = {I.vertexEquiv.symm c} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (I.vertexEquiv.eq_symm_apply).symm
    have hDeleted : Finset.univ.filter (fun e : Fin r =>
        e ∉ Set.range (Equiv.refl (Fin r)).toEmbedding ∧ I.vertexEquiv (D.edgeVertex (e,0)) = c) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => h.1 ⟨e,rfl⟩
    rw [hPre, hDeleted]
    simp only [Finset.card_singleton, Finset.sum_singleton, Finset.card_empty, add_zero]
    exact congrArg (· + 1) (by simpa only [Equiv.apply_symm_apply] using I.genus_eq (I.vertexEquiv.symm c))

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  (labels : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- Observable based on the genuine physical shapes, integrating with the
full reciprocal factorial of the unordered paper count. -/
def nativeUnorderedPenaltySectorCount (h l v w : ℕ) (θ L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  (r.factorial : ℝ≥0∞)⁻¹ * ∑ o : T.Orbit g n r,
    (Nat.card (PenaltySectorRoots (T.cut o) h l v w θ) : ℝ≥0∞) *
      trueShapeLengthSum A hc labels (T.cut o) L (sumLengthTest r L) X

variable {X : G.Moduli g n (fun _ => 0)}
local notation "B" => A.model g n X
local notation "l₀" => chosenSourceLift (BorderedGeometry.surface B)
local instance nativePenaltySectorDiscrete : DiscreteTopology (l₀).group := chosenSourceLift_discrete (B).surface
local instance nativePenaltySectorFree : IsCancelSMul (l₀).group ℍ := chosenSourceLift_free (B).surface

/-- One genuine admissible actual shape forces its unordered count to be
at least one, using all distinct orderings of the same physical cuffs. -/
theorem one_le_native_penalty_sector_count {W : ℝ} (h l v w : ℕ) (θ L : ℝ)
    (σ : Window B r W) (o : T.Orbit g n r)
    (I : (descriptor B (hc g n X) l₀ (labels X) σ).Isomorphism (T.cut o))
    (c : PenaltySectorRoots (T.cut o) h l v w θ) (hL : (∑ i, (B).curves.length (σ.val i)) ≤ L) :
    1 ≤ nativeUnorderedPenaltySectorCount A hc T (r:=r) labels h l v w θ L X := by
  have hLen (i : Fin r) : 0 ≤ (B).curves.length (σ.val i) := by
    rw [← primitiveEquiv_length (B).surface (hc g n X) (B).curves l₀]
    exact (Classes.length_pos _ _).le
  let τ (e : Equiv.Perm (Fin r)) : Window B r L := ⟨σ.val ∘ e,
    σ.property.1.comp e.injective, fun i => σ.property.2.1 (e i),
    fun i j hij => σ.property.2.2.1 (e i) (e j) (e.injective.ne hij),
    fun i => (Finset.single_le_sum (fun j _ => hLen j) (Finset.mem_univ (e i))).trans hL⟩
  let D := descriptor B (hc g n X) l₀ (labels X) σ
  let E (e : Equiv.Perm (Fin r)) := descriptor B (hc g n X) l₀ (labels X) (τ e)
  let M (F : MulticurveCutData n r) := Nat.card (PenaltySectorRoots F h l v w θ)
  have hM : 1 ≤ M (T.cut o) := by
    have hFinite : Finite (PenaltySectorRoots (T.cut o) h l v w θ) := by
      unfold PenaltySectorRoots
      infer_instance
    exact Nat.card_pos_iff.mpr ⟨⟨c⟩,hFinite⟩
  have hMD : 1 ≤ M D := by
    have he : M (T.cut o) = M D :=
      penalty_sector_root_card_reindex (Equiv.refl (Fin r)) (cutIsomorphismAsGluing I) h l v w θ
    exact he ▸ hM
  let U (e : Equiv.Perm (Fin r)) : D.Gluing e.toEmbedding (E e) :=
    nativeOrderedCutGluing (l₀).group (nativeTuple B (hc g n X) l₀ σ)
      (nativeTuple_injective B (hc g n X) l₀ σ)
      (nativeTuple_simple B (hc g n X) l₀ σ) (nativeTuple_disjoint B (hc g n X) l₀ σ)
      (source_lift_finite_area (B).surface (hc g n X) l₀) (labels X) e.toEmbedding
  have hME (e : Equiv.Perm (Fin r)) : 1 ≤ M (E e) := by
    have he : M (E e) = M D := penalty_sector_root_card_reindex e (U e) h l v w θ
    exact he.symm ▸ hMD
  choose p hp using fun e => (exists_unique_catalogue A T hc X (labels X) (τ e)).exists
  let J := Σ _ : T.Orbit g n r, Window B r L
  let f (e : Equiv.Perm (Fin r)) : J := ⟨p e, τ e⟩
  let F (j : J) : ℝ≥0∞ := (M (T.cut j.1) : ℝ≥0∞) *
    if Nonempty ((descriptor B (hc g n X) l₀ (labels X) j.2).Isomorphism (T.cut j.1))
    then sumLengthTest r L (fun i => (B).curves.length (j.2.val i)) else 0
  have hFi : Function.Injective f := by
    intro e d he
    have hh := congrArg (fun j : J => j.2.val) he
    exact Equiv.ext fun i => σ.property.1 (congrFun hh i)
  have hOne (e : Equiv.Perm (Fin r)) : 1 ≤ F (f e) := by
    have hEq : M (T.cut (p e)) = M (E e) := penalty_sector_root_card_reindex (Equiv.refl (Fin r))
      (cutIsomorphismAsGluing (hp e).some) h l v w θ
    have hpM : (1 : ℝ≥0∞) ≤ M (T.cut (p e)) := by
      exact_mod_cast hEq.symm ▸ hME e
    have hSum : (∑ i, (B).curves.length ((τ e).val i)) ≤ L := by
      change (∑ i, (B).curves.length (σ.val (e i))) ≤ L
      exact (Equiv.sum_comp e (fun i => (B).curves.length (σ.val i))).trans_le hL
    change 1 ≤ (M (T.cut (p e)) : ℝ≥0∞) * _
    rw [ite_eq_left (hp e), sumLengthTest, ite_eq_left hSum, mul_one]
    exact hpM
  have hTot : (r.factorial : ℝ≥0∞) ≤ ∑' j : J, F j := by
    calc
      _ = ∑' _e : Equiv.Perm (Fin r), (1 : ℝ≥0∞) := by
        simp [tsum_fintype, Fintype.card_perm, nsmul_eq_mul]
      _ ≤ ∑' e, F (f e) := ENNReal.tsum_le_tsum hOne
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hFi F
  have hcF : (∑' j : J, F j) = ∑ p : T.Orbit g n r,
      (M (T.cut p) : ℝ≥0∞) * trueShapeLengthSum A hc labels (T.cut p) L (sumLengthTest r L) X := by
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun p _ => by rw [trueShapeLengthSum, ← ENNReal.tsum_mul_left]
  rw [hcF] at hTot
  calc
    1 = (r.factorial : ℝ≥0∞)⁻¹ * r.factorial :=
      (ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp)).symm
    _ ≤ _ := by unfold nativeUnorderedPenaltySectorCount; gcongr

variable (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)

include RG MI Slices in
/-- The actual sector moment is exactly the old kernel moment. This holds
by the true marked-source disintegration on the same WP family. -/
theorem native_penalty_sector_count_integral_eq
    (hst : WP.Stable g n) (hLabels : SourceLabelsAgree A hc labels W₀ hst)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (h l v w : ℕ) (θ L : ℝ) :
    Measurable (nativeUnorderedPenaltySectorCount A hc T (r:=r) labels h l v w θ L) ∧
    (∫⁻ X, nativeUnorderedPenaltySectorCount A hc T (r:=r) labels h l v w θ L X ∂wpProbability G g n) =
      ∫⁻ X, unorderedPenaltySectorCount T (r:=r) h l v w θ L X ∂wpProbability G g n := by
  let F := sumLengthTest r L
  let D (o : T.Orbit g n r) := trueShapeLengthSum A hc labels (T.cut o) L F
  let U (o : T.Orbit g n r) := T.orbitSum o F
  have hLaws (o : T.Orbit g n r) := WP.V5.AnnularMean.actual_shape_length_weighted_integral
    A hc T MI W₀ Slices labels hst hLabels h11 h20 o L F (sumLengthTest_measurable r L)
  have hTest (o : T.Orbit g n r) (Y : G.Moduli g n (fun _ => 0)) :
      T.orbitSum o (fun x => cutLengthTest r L x * F x) Y = U o Y := by
    unfold U MulticurveTopology.orbitSum
    apply tsum_congr
    intro γ
    change cutLengthTest r L (fun i => H.length (γ.val i)) * F (fun i => H.length (γ.val i)) =
      F (fun i => H.length (γ.val i))
    by_cases hs : (∑ i, H.length (γ.val i)) ≤ L
    · have hBox (i : Fin r) : H.length (γ.val i) ≤ L :=
        (Finset.single_le_sum (fun j _ => (H.length_pos (γ.val j)).le) (Finset.mem_univ i)).trans hs
      have hB : (fun i => H.length (γ.val i)) ∈ cutLengthBox r L :=
        ⟨fun i => (H.length_pos (γ.val i)).le, hBox⟩
      rw [cutLengthTest, indicator_of_mem hB, one_mul]
    · simp [F,sumLengthTest,hs]
  have hInt (o : T.Orbit g n r) :
      (∫⁻ X, D o X ∂wpProbability G g n) = ∫⁻ X, U o X ∂wpProbability G g n := by
    have heq := (hLaws o).2
    simp only [hTest o] at heq
    simp only [wpProbability, lintegral_smul_measure, smul_eq_mul, D, heq]
  let M (o : T.Orbit g n r) := (Nat.card (PenaltySectorRoots (T.cut o) h l v w θ) : ℝ≥0∞)
  have hD (o : T.Orbit g n r) : Measurable (D o) := (hLaws o).1
  have hU (o : T.Orbit g n r) : Measurable (U o) := MI.orbitSum_measurable o F (sumLengthTest_measurable r L)
  let d (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0)) := M o * D o X
  let u (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0)) := M o * U o X
  have hd (o : T.Orbit g n r) : Measurable (d o) := measurable_const.mul (hD o)
  have hu (o : T.Orbit g n r) : Measurable (u o) := measurable_const.mul (hU o)
  refine ⟨measurable_const.mul (Finset.measurable_sum _ (fun o _ => hd o)),?_⟩
  simp_rw [unordered_penalty_sector_count_eq T RG]
  change (∫⁻ X, (r.factorial : ℝ≥0∞)⁻¹ * ∑ o, d o X ∂_) =
    ∫⁻ X, (r.factorial : ℝ≥0∞)⁻¹ * ∑ o, u o X ∂_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun o _ => hd o)),
    lintegral_const_mul _ (Finset.measurable_sum _ (fun o _ => hu o)),
    lintegral_finsetSum _ (fun o _ => hd o), lintegral_finsetSum _ (fun o _ => hu o)]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  change (∫⁻ X, M o * D o X ∂_) = ∫⁻ X, M o * U o X ∂_
  rw [lintegral_const_mul _ (hD o), lintegral_const_mul _ (hU o), hInt o]

end WP.V5.Stage1.DenseCuspZero
