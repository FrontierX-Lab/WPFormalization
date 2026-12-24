import Papers.WP.Proof.Spectral.Dense.CuspPenalty.StarReindex
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.CutIntegral

/-! The physical marked pairs of (R.6) can be counted by finite cuff sets
weighted by the number of eligible marked regions. This counts two
eligible regions twice, including when neither has cusps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.V5.CompetingCuts

private def cuffEnumeration {A : Type*} {r : ℕ} (f : Fin r → A) (hf : Function.Injective f) :
    Fin r ≃ (Finset.univ.image f : Finset A) :=
  Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩) (by
    constructor
    · intro a b h
      exact hf (congrArg Subtype.val h)
    · rintro ⟨a,ha⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
      exact ⟨i,Subtype.ext hi⟩)

/-- Every physical finite set has all r! ordered enumerations. -/
private def orderedCuffSetsEquiv {A : Type*} {r : ℕ} (p : (Fin r → A) → Prop)
    (hi : ∀ f, p f → Function.Injective f)
    (hp : ∀ f, p f → ∀ e : Equiv.Perm (Fin r), p (f ∘ e)) :
    UnorderedWitness p × Equiv.Perm (Fin r) ≃ {f : Fin r → A // p f} := by
  let pick (s : UnorderedWitness p) := s.property.choose
  have hPick (s : UnorderedWitness p) : p (pick s) ∧ Finset.univ.image (pick s) = s.val :=
    s.property.choose_spec
  let F (a : UnorderedWitness p × Equiv.Perm (Fin r)) : {f : Fin r → A // p f} :=
    ⟨pick a.1 ∘ a.2, hp _ (hPick a.1).1 a.2⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · rintro ⟨s,e⟩ ⟨t,d⟩ h
    have hfun := congrArg Subtype.val h
    have hsets : Finset.univ.image (pick s ∘ e) = Finset.univ.image (pick t ∘ d) :=
      congrArg (fun f : Fin r → A => Finset.univ.image f) hfun
    have hs : s=t := Subtype.ext (by simpa only [Function.comp_def,range_comp_perm,(hPick s).2,
      (hPick t).2] using hsets)
    subst t
    have he : e=d := Equiv.ext fun i => hi _ (hPick s).1 (congrFun hfun i)
    subst d
    rfl
  · rintro ⟨f,hf⟩
    let s : UnorderedWitness p := ⟨Finset.univ.image f,f,hf,rfl⟩
    let S := cuffEnumeration (pick s) (hi _ (hPick s).1)
    let R := cuffEnumeration f (hi _ hf)
    let E : (Finset.univ.image f : Finset A) ≃ (Finset.univ.image (pick s) : Finset A) :=
      Equiv.subtypeEquivRight (fun _ => by rw [(hPick s).2])
    let e := (R.trans E).trans S.symm
    refine ⟨(s,e),Subtype.ext (funext fun i => ?_)⟩
    exact congrArg Subtype.val (S.apply_symm_apply (E (R i)))

private theorem weighted_unordered_cuff_count {A : Type*} {r : ℕ} (p : (Fin r → A) → Prop)
    (hi : ∀ f, p f → Function.Injective f)
    (hp : ∀ f, p f → ∀ e : Equiv.Perm (Fin r), p (f ∘ e))
    (w : {f : Fin r → A // p f} → ℝ≥0∞)
    (hw : ∀ (f : {f : Fin r → A // p f}) (e : Equiv.Perm (Fin r)),
      w ⟨f.val ∘ e, hp _ f.property e⟩ = w f) :
    (∑' s : UnorderedWitness p, w ⟨s.property.choose,s.property.choose_spec.1⟩) =
      (r.factorial : ℝ≥0∞)⁻¹ * ∑' f, w f := by
  have hs := (orderedCuffSetsEquiv p hi hp).tsum_eq w
  rw [ENNReal.tsum_prod'] at hs
  have hterm (s : UnorderedWitness p) (e : Equiv.Perm (Fin r)) :
      w (orderedCuffSetsEquiv p hi hp (s,e)) = w ⟨s.property.choose,s.property.choose_spec.1⟩ :=
    hw ⟨s.property.choose,s.property.choose_spec.1⟩ e
  simp only [hterm,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul] at hs
  rw [ENNReal.tsum_mul_left] at hs
  rw [← hs,← mul_assoc,ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp),one_mul]

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ} (X : G.Moduli g n (fun _ => 0))

/-- The actual ordered tuples used in Appendix R, prior to their central
marks and total length test. -/
def penaltyCuffTuple (f : Fin r → H.Primitive g n X) : Prop :=
  ∃ o : T.Orbit g n r, T.orbitMem o X f

private def penaltyTupleOrbit (f : {f : Fin r → H.Primitive g n X // penaltyCuffTuple T X f}) :
    T.Orbit g n r := f.property.choose

private theorem penaltyTupleOrbit_spec
    (f : {f : Fin r → H.Primitive g n X // penaltyCuffTuple T X f}) :
    T.orbitMem (penaltyTupleOrbit T X f) X f.val := f.property.choose_spec

private theorem penaltyTupleOrbit_unique
    (f : {f : Fin r → H.Primitive g n X // penaltyCuffTuple T X f})
    (o : T.Orbit g n r) (ho : T.orbitMem o X f.val) :
    penaltyTupleOrbit T X f = o := by
  obtain ⟨p,_,hp⟩ := T.orbit_partition X f.val (T.orbit_injective o X f.val ho)
    (T.orbit_simple o X f.val ho) (T.orbit_disjoint o X f.val ho)
  exact (hp _ (penaltyTupleOrbit_spec T X f)).trans (hp _ ho).symm

private theorem penaltyCuffTuple_perm (RG : MulticurveRestrictionGeometry G H T)
    (f : Fin r → H.Primitive g n X) (hf : penaltyCuffTuple T X f) (e : Equiv.Perm (Fin r)) :
    penaltyCuffTuple T X (f ∘ e) := by
  obtain ⟨o,ho⟩ := hf
  exact ⟨RG.restrictOrbit e.toEmbedding o,RG.orbitMem_restrict e.toEmbedding o X f ho⟩

private def penaltyTupleWeight (M : MulticurveCutData n r → ℕ) (L : ℝ)
    (f : {f : Fin r → H.Primitive g n X // penaltyCuffTuple T X f}) : ℝ≥0∞ :=
  (M (T.cut (penaltyTupleOrbit T X f)) : ℝ≥0∞) *
    sumLengthTest r L (H.length ∘ f.val)

private theorem penaltyTupleWeight_perm (RG : MulticurveRestrictionGeometry G H T)
    (M : MulticurveCutData n r → ℕ)
    (hM : ∀ {D E : MulticurveCutData n r} (e : Equiv.Perm (Fin r)),
      D.Gluing e.toEmbedding E → M E = M D) (L : ℝ)
    (f : {f : Fin r → H.Primitive g n X // penaltyCuffTuple T X f}) (e : Equiv.Perm (Fin r)) :
    penaltyTupleWeight T X M L ⟨f.val ∘ e,penaltyCuffTuple_perm T X RG _ f.property e⟩ =
      penaltyTupleWeight T X M L f := by
  let o := penaltyTupleOrbit T X f
  let f' : {f : Fin r → H.Primitive g n X // penaltyCuffTuple T X f} :=
    ⟨f.val ∘ e,penaltyCuffTuple_perm T X RG _ f.property e⟩
  have ho : penaltyTupleOrbit T X f' = RG.restrictOrbit e.toEmbedding o :=
    penaltyTupleOrbit_unique T X f' _ (RG.orbitMem_restrict e.toEmbedding o X f.val
      (penaltyTupleOrbit_spec T X f))
  change penaltyTupleWeight T X M L f' = _
  unfold penaltyTupleWeight
  rw [ho, hM e (RG.cut_restrict e.toEmbedding o).some]
  congr 1
  unfold sumLengthTest
  rw [show (∑ i : Fin r, (H.length ∘ f'.val) i) = ∑ i : Fin r, (H.length ∘ f.val) i from
    by
      change (∑ i, H.length (f.val (e i))) = ∑ i, H.length (f.val i)
      exact Equiv.sum_comp e (fun i => H.length (f.val i))]

/-- Weight each actual unordered set by a natural number read from its
genuine cut data. For a reordering-invariant weight the enumeration
is immaterial. -/
def unorderedWeightedCutCount (M : MulticurveCutData n r → ℕ) (L : ℝ) : ℝ≥0∞ :=
  ∑' s : UnorderedWitness (penaltyCuffTuple T (r:=r) X),
    penaltyTupleWeight T X M L ⟨s.property.choose,s.property.choose_spec.1⟩

/-- The actual eligible central components of each unordered cut. -/
def unorderedPenaltyCount (h a : ℕ) (L : ℝ) : ℝ≥0∞ :=
  unorderedWeightedCutCount T (r:=r) X (fun D => Nat.card (PenaltyCentralComponents D h a)) L

private def penaltyTuplesByOrbit :
    (Σ o : T.Orbit g n r, {f : Fin r → H.Primitive g n X // T.orbitMem o X f}) ≃
      {f : Fin r → H.Primitive g n X // penaltyCuffTuple T X f} where
  toFun x := ⟨x.2.val,x.1,x.2.property⟩
  invFun f := ⟨penaltyTupleOrbit T X f,f.val,penaltyTupleOrbit_spec T X f⟩
  left_inv x := by
    rcases x with ⟨o,f,hf⟩
    have ho := penaltyTupleOrbit_unique T X ⟨f,o,hf⟩ o hf
    refine Sigma.ext ho ?_
    exact (Subtype.heq_iff_coe_eq (fun f' => by
      change T.orbitMem (penaltyTupleOrbit T X ⟨f,o,hf⟩) X f' ↔ T.orbitMem o X f'
      rw [ho])).mpr rfl
  right_inv f := Subtype.ext rfl

/-- Exact original reciprocal factorial for marked pairs (Γ,A), followed
by the actual finite ordered-orbit sum. Root multiplicity is counted
inside each actual cut before removing edge labels. -/
theorem unordered_weighted_cut_count_eq (RG : MulticurveRestrictionGeometry G H T)
    (M : MulticurveCutData n r → ℕ)
    (hM : ∀ {D E : MulticurveCutData n r} (e : Equiv.Perm (Fin r)),
      D.Gluing e.toEmbedding E → M E = M D) (L : ℝ) :
    unorderedWeightedCutCount T X M L =
      (r.factorial : ℝ≥0∞)⁻¹ * ∑ o : T.Orbit g n r,
        (M (T.cut o) : ℝ≥0∞) *
          T.orbitSum o (sumLengthTest r L) X := by
  unfold unorderedWeightedCutCount
  rw [weighted_unordered_cuff_count (penaltyCuffTuple T X)
    (fun f hf => T.orbit_injective hf.choose X f hf.choose_spec)
    (penaltyCuffTuple_perm T X RG) (penaltyTupleWeight T X M L)
    (penaltyTupleWeight_perm T X RG M hM L)]
  rw [← (penaltyTuplesByOrbit T X).tsum_eq (penaltyTupleWeight T X M L)]
  rw [ENNReal.tsum_sigma',tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [MulticurveTopology.orbitSum,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro f
  unfold penaltyTupleWeight
  rw [penaltyTupleOrbit_unique T X _ o f.property]
  rfl

set_option maxHeartbeats 1000000 in
/-- A single qualifying actual marked cut forces the physical unordered
count to be at least one, irrespective of its chosen cuff enumeration. -/
theorem one_le_unordered_weighted_cut_count
    (RG : MulticurveRestrictionGeometry G H T)
    (M : MulticurveCutData n r → ℕ)
    (hM : ∀ {D E : MulticurveCutData n r} (e : Equiv.Perm (Fin r)),
      D.Gluing e.toEmbedding E → M E = M D)
    (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (hf : T.orbitMem o X f)
    (hm : 1 ≤ M (T.cut o)) (L : ℝ) (hL : (∑ i,H.length (f i)) ≤ L) :
    1 ≤ unorderedWeightedCutCount T X M L := by
  let e := orderedCuffSetsEquiv (penaltyCuffTuple T (r:=r) X)
    (fun f hf => T.orbit_injective hf.choose X f hf.choose_spec) (penaltyCuffTuple_perm T X RG)
  let F : {f : Fin r → H.Primitive g n X // penaltyCuffTuple T X f} := ⟨f,o,hf⟩
  obtain ⟨⟨s,p⟩,hp⟩ := e.surjective F
  have hWeight := penaltyTupleWeight_perm T X RG M hM L
    ⟨s.property.choose,s.property.choose_spec.1⟩ p
  change penaltyTupleWeight T X M L (e (s,p)) =
    penaltyTupleWeight T X M L ⟨s.property.choose,s.property.choose_spec.1⟩ at hWeight
  calc
    _ ≤ penaltyTupleWeight T X M L F := by
      unfold penaltyTupleWeight
      rw [penaltyTupleOrbit_unique T X F o hf]
      have hlen : sumLengthTest r L (H.length ∘ F.val)=1 := by
        simp only [sumLengthTest,Function.comp_apply]
        exact ite_eq_left hL
      rw [hlen,mul_one]
      exact_mod_cast hm
    _ = penaltyTupleWeight T X M L ⟨s.property.choose,s.property.choose_spec.1⟩ :=
      (congrArg (penaltyTupleWeight T X M L) hp).symm.trans hWeight
    _ ≤ _ := ENNReal.le_tsum (f:=fun s =>
      penaltyTupleWeight T X M L ⟨s.property.choose,s.property.choose_spec.1⟩) s

/-- The weighted original count is measurable whenever its finite cut
weight is invariant under the actual reorderings. -/
theorem unordered_weighted_cut_count_measurable
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (M : MulticurveCutData n r → ℕ)
    (hM : ∀ {D E : MulticurveCutData n r} (e : Equiv.Perm (Fin r)),
      D.Gluing e.toEmbedding E → M E = M D) (L : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => unorderedWeightedCutCount T X M L) := by
  simp_rw [unordered_weighted_cut_count_eq T _ RG M hM]
  exact measurable_const.mul (Finset.measurable_sum _ fun o _ =>
    measurable_const.mul (MI.orbitSum_measurable o _ (sumLengthTest_measurable r L)))

/-- Exact original reciprocal factorial for the genus-and-cusp filtered
marked central regions of (R.6). -/
theorem unordered_penalty_count_eq (RG : MulticurveRestrictionGeometry G H T)
    (h a : ℕ) (L : ℝ) :
    unorderedPenaltyCount T (r:=r) X h a L =
      (r.factorial : ℝ≥0∞)⁻¹ * ∑ o : T.Orbit g n r,
        (Nat.card (PenaltyCentralComponents (T.cut o) h a) : ℝ≥0∞) *
          T.orbitSum o (sumLengthTest r L) X := by
  apply unordered_weighted_cut_count_eq T X RG
  intro D E e R
  symm
  apply Nat.card_congr
  refine (reindexPenaltyVertex e R).subtypeEquiv ?_
  intro c
  simp only [reindexPenaltyVertex_genus,reindexPenaltyVertex_cusps,reindexPenaltyVertex_root e R c]

/-- The marked physical count is measurable by the original finite sum
of ordered WP orbit counts. -/
theorem unordered_penalty_measurable (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (h a : ℕ) (L : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      unorderedPenaltyCount T (r:=r) X h a L) := by
  simp_rw [unordered_penalty_count_eq T _ RG]
  exact measurable_const.mul (Finset.measurable_sum _ fun o _ =>
    measurable_const.mul (MI.orbitSum_measurable o _ (sumLengthTest_measurable r L)))

/-- Reorder the physical count before unfolding the individual ordered
Mirzakhani integrals. The only weight is the number of accepted marks in
that actual cut. -/
theorem unordered_weighted_cut_expectation (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (M : MulticurveCutData n r → ℕ)
    (hM : ∀ {D E : MulticurveCutData n r} (e : Equiv.Perm (Fin r)),
      D.Gluing e.toEmbedding E → M E = M D) (L : ℝ) :
    (∫⁻ X, unorderedWeightedCutCount T (g:=g) X M L ∂wpProbability G g n) =
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
        ∑ o : T.Orbit g n r, (M (T.cut o) : ℝ≥0∞) *
          ∫⁻ X, T.orbitSum o (sumLengthTest r L) X ∂G.wpMeasure g n (fun _ => 0) := by
  have hm (o : T.Orbit g n r) : Measurable (T.orbitSum o (sumLengthTest r L)) :=
    MI.orbitSum_measurable o _ (sumLengthTest_measurable r L)
  have hw (o : T.Orbit g n r) : Measurable (fun X =>
      (M (T.cut o) : ℝ≥0∞) * T.orbitSum o (sumLengthTest r L) X) :=
    measurable_const.mul (hm o)
  simp_rw [unordered_weighted_cut_count_eq T _ RG M hM]
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,lintegral_const_mul _
    (Finset.measurable_sum _ fun o _ => hw o),←mul_assoc,lintegral_finsetSum _ (fun o _ => hw o)]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  exact lintegral_const_mul _ (hm o)

/-- The actual unordered marked WP expectation in (R.6) before regrouping
complement types. Every physical root contributes once and only the
ordered Mirzakhani integration law and the existing cut reindexing are
used. -/
theorem unordered_penalty_expectation_eq (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (hst : Stable g n)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (h a : ℕ) (L : ℝ) :
    (∫⁻ X, unorderedPenaltyCount T (r:=r) X h a L ∂wpProbability G g n) =
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
        ∑ o : T.Orbit g n r,
          (Nat.card (PenaltyCentralComponents (T.cut o) h a) : ℝ≥0∞) *
          T.coefficient o *
          ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
            sumLengthTest r L x * ENNReal.ofReal ((T.cut o).volumeProduct G x) *
              ∏ i, ENNReal.ofReal (x i) := by
  have hM {D E : MulticurveCutData n r} (e : Equiv.Perm (Fin r)) (R : D.Gluing e.toEmbedding E) :
      Nat.card (PenaltyCentralComponents E h a) = Nat.card (PenaltyCentralComponents D h a) := by
    symm
    apply Nat.card_congr
    refine (reindexPenaltyVertex e R).subtypeEquiv ?_
    intro c
    simp only [reindexPenaltyVertex_genus,reindexPenaltyVertex_cusps,reindexPenaltyVertex_root e R c]
  unfold unorderedPenaltyCount
  rw [unordered_weighted_cut_expectation T RG MI _ hM]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [MI.orbit_integral o hst h11 h20 _ (sumLengthTest_measurable r L),mul_assoc]

/-- Before the complement allocation of (R.5), the physical unordered
expectation has exactly the (R.7) length factor against the actual
zero-boundary products of the marked cuts. -/
theorem unordered_penalty_expectation_le_zero_boundary
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (hst : Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hr : 1 ≤ r) (h a : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ X, unorderedPenaltyCount T (r:=r) X h a L ∂wpProbability G g n) ≤
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹ * (r.factorial : ℝ≥0∞)⁻¹ *
        ∑ o : T.Orbit g n r,
          (Nat.card (PenaltyCentralComponents (T.cut o) h a) : ℝ≥0∞) *
          T.coefficient o *
          ENNReal.ofReal (cutCuspVolume P (T.cut o)*Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) := by
  rw [unordered_penalty_expectation_eq T RG MI hst h11 h20 h a L]
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro o _
  exact mul_le_mul' le_rfl (actual_cut_simplex_integral_upper G (T.cut o) (T.cut_stable o)
    (CutGraphData.boundaryCount_pos (T.cut o) hr (T.cut_connected o)) hr L hL)

end WP.V5.DenseGeometry
