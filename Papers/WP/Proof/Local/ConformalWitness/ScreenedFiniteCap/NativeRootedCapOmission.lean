import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeSaturation

/-! Borel counts for omitted actual open planar cap roots. A deep root
can be arbitrarily far from the waist, so the count exhausts all original
primitive representatives without a fixed displacement bound. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.DeckPathBorel
open WP.V5.Local.SamplingCounting WP.V5.Local.AxisIntersection WP.V5.Local.BorderedSource WP.V5.Local.FN

/-- Exact initial conditions for the original root on a finite k=j+2
cap, prior to imposing the screen or its depth cutoff. -/
def nativeOpenCapRootWaistAt (accepts : WaistSideRoot → Prop) (j : ℕ) (d L : ℝ)
    (x : ℍ) (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  ∃ p : WaistSideRoot, p.val = ((Γ,a),x) ∧
    IsPrimitiveIn p.val.1.1.val.group p.val.1.2 ∧
    hasSimpleWaistTrace p.val.1.1 p.val.1.2 ∧
    waistSeparates p ∧ pslWaistLength p.val.1.2 ∈ Icc d L ∧
    (hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
      ¬hasAtLeastCuspClasses (waistSideGroup p) (j+3)) ∧
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = ENNReal.ofReal (2*Real.pi*((j : ℝ)+1)) ∧
    accepts p

theorem measurableSet_nativeOpenCapRootWaistAt (accepts : WaistSideRoot → Prop)
    (hAccept : MeasurableSet {p | accepts p}) (j : ℕ) (d L : ℝ) (x : ℍ) :
    MeasurableSet {q : SurfaceGroup × PSL2 | nativeOpenCapRootWaistAt accepts j d L x q.1 q.2} := by
  let A : Set WaistSideRoot := {p |
    IsPrimitiveIn p.val.1.1.val.group p.val.1.2 ∧
    hasSimpleWaistTrace p.val.1.1 p.val.1.2 ∧
    waistSeparates p ∧ pslWaistLength p.val.1.2 ∈ Icc d L ∧
    (hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
      ¬hasAtLeastCuspClasses (waistSideGroup p) (j+3)) ∧
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = ENNReal.ofReal (2*Real.pi*((j : ℝ)+1)) ∧
    accepts p}
  have hBase : Measurable (fun p : WaistSideRoot => p.val.1) := measurable_fst.comp measurable_subtype_coe
  have hL := measurable_pslWaistLength.comp (measurable_snd.comp hBase)
  have hArea : MeasurableSet {p : WaistSideRoot | waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      ENNReal.ofReal (2*Real.pi*((j : ℝ)+1))} :=
    (measurable_waistOpenSideArea.comp measurable_subtype_coe) (measurableSet_singleton _)
  have hA : MeasurableSet A :=
    (measurableSet_primitiveRelation.preimage hBase).inter
       ((measurableSet_hasSimpleWaistTrace.preimage hBase).inter
         (measurableSet_waistSeparates.inter ((hL measurableSet_Icc).inter
           ((measurableSet_waistSide_hasExactCuspCount (j+2)).inter (hArea.inter hAccept)))))
  have hEmbedding : MeasurableEmbedding (fun p : WaistSideRoot => p.val) :=
    MeasurableEmbedding.subtype_coe measurableSet_waistSideRoot
  let e (q : SurfaceGroup × PSL2) := (q,x)
  have he : Measurable e := measurable_id.prodMk measurable_const
  convert (hEmbedding.measurableSet_image.mpr hA).preimage he using 1
  ext q
  change (∃ p : WaistSideRoot, p.val = e q ∧ p ∈ A) ↔ ∃ p : WaistSideRoot, p ∈ A ∧ p.val = e q
  exact exists_congr fun _ => and_comm

/-- The exact planar test at the original upright root. -/
def nativeOpenCapRootWaist (accepts : WaistSideRoot → Prop) (j : ℕ) (d L : ℝ)
    (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  nativeOpenCapRootWaistAt accepts j d L UpperHalfPlane.I Γ a

theorem measurableSet_nativeOpenCapRootWaist (accepts : WaistSideRoot → Prop)
    (hAccept : MeasurableSet {p | accepts p}) (j : ℕ) (d L : ℝ) :
    MeasurableSet {q : SurfaceGroup × PSL2 | nativeOpenCapRootWaist accepts j d L q.1 q.2} :=
  measurableSet_nativeOpenCapRootWaistAt accepts hAccept j d L UpperHalfPlane.I

/-- The count is over distinct unoriented waists, including roots lying
beyond every preassigned finite distance box. -/
def nativeOpenCapRootCount (accepts : WaistSideRoot → Prop) (j : ℕ) (d L : ℝ)
    (Γ : SurfaceGroup) : ℝ≥0∞ :=
  ⨆ m : ℕ, if ∃ a : Fin m → PSL2, (∀ i, nativeOpenCapRootWaist accepts j d L Γ (a i)) ∧
    Pairwise fun i l => ¬cuspConjugate Γ (a i) (a l) then (m : ℝ≥0∞) else 0

theorem measurable_nativeOpenCapRootCount (accepts : WaistSideRoot → Prop)
    (hAccept : MeasurableSet {p | accepts p}) (j : ℕ) (d L : ℝ) :
    Measurable (nativeOpenCapRootCount accepts j d L) := by
  unfold nativeOpenCapRootCount
  apply Measurable.iSup
  intro m
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_pairwise_waist_witnesses _
    (measurableSet_nativeOpenCapRootWaist accepts hAccept j d L)
  rintro Γ a ⟨p,hp,_⟩
  have h := p.property.1
  rwa [hp] at h

/-- Both the omitted Fricke condition and the discarded original cusp
truncation condition give concrete Borel root counts. -/
theorem measurable_native_open_cap_omissions {Q : CofiniteSurfaceGroup} {k : ℕ}
    (R : PeripheralSystem Q.val k) (Z : Set (Fin k)) (σ : Set (TotalModuli R Z))
    {u : ℕ} (b : Fin u → Deck Q.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (j : ℕ) (d L t : ℝ) :
    Measurable (nativeOpenCapRootCount (fun p => ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p)) j d L) ∧
    Measurable (nativeOpenCapRootCount (fun p => waistSideDeepCusp p t) j d L) := by
  exact ⟨measurable_nativeOpenCapRootCount _
      ((measurableSet_groupInIntrinsicFrickeScreen R Z σ b hb hσ).preimage measurable_waistSideGroup).compl j d L,
    measurable_nativeOpenCapRootCount _
      (measurableSet_waistSideDeepCusp.preimage (measurable_id.prodMk (measurable_const (a := t)))) j d L⟩

theorem nativeOpenCapRootCount_mono {A B : WaistSideRoot → Prop}
    (h : ∀ p, A p → B p) (j : ℕ) (d L : ℝ) (Γ : SurfaceGroup) :
    nativeOpenCapRootCount A j d L Γ ≤ nativeOpenCapRootCount B j d L Γ := by
  unfold nativeOpenCapRootCount
  refine iSup_mono fun m => ?_
  split_ifs with hA hB hB
  · exact le_rfl
  · exfalso
    apply hB
    obtain ⟨a,ha,hd⟩ := hA
    refine ⟨a,fun i => ?_,hd⟩
    obtain ⟨p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,hAccept⟩ := ha i
    exact ⟨p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,h _ hAccept⟩
  · exact zero_le
  · exact le_rfl

private theorem nativeOpenCapRootCount_or_le_add (A B : WaistSideRoot → Prop)
    (j : ℕ) (d L : ℝ) (Γ : SurfaceGroup) :
    nativeOpenCapRootCount (fun p => A p ∨ B p) j d L Γ ≤
      nativeOpenCapRootCount A j d L Γ + nativeOpenCapRootCount B j d L Γ := by
  classical
  unfold nativeOpenCapRootCount
  apply iSup_le
  intro m
  split_ifs with hAB
  · obtain ⟨a,ha,hDistinct⟩ := hAB
    let P (i : Fin m) : Prop := nativeOpenCapRootWaist A j d L Γ (a i)
    let I := {i : Fin m // P i}
    let J := {i : Fin m // ¬ P i}
    let e := Fintype.equivFin I
    let f := Fintype.equivFin J
    have hCount₁ : (Fintype.card I : ℝ≥0∞) ≤
        ⨆ q : ℕ, if ∃ u : Fin q → PSL2, (∀ i, nativeOpenCapRootWaist A j d L Γ (u i)) ∧
          Pairwise fun i l => ¬cuspConjugate Γ (u i) (u l) then (q : ℝ≥0∞) else 0 := by
      apply le_iSup_of_le (Fintype.card I)
      have h : ∃ u : Fin (Fintype.card I) → PSL2, (∀ i, nativeOpenCapRootWaist A j d L Γ (u i)) ∧
          Pairwise fun i l => ¬cuspConjugate Γ (u i) (u l) :=
        ⟨fun i => a (e.symm i).val,fun i => (e.symm i).property,
          fun i l hne => hDistinct ((Subtype.val_injective.comp e.symm.injective).ne hne)⟩
      rw [ite_eq_left h]
    have hCount₂ : (Fintype.card J : ℝ≥0∞) ≤
        ⨆ q : ℕ, if ∃ u : Fin q → PSL2, (∀ i, nativeOpenCapRootWaist B j d L Γ (u i)) ∧
          Pairwise fun i l => ¬cuspConjugate Γ (u i) (u l) then (q : ℝ≥0∞) else 0 := by
      apply le_iSup_of_le (Fintype.card J)
      have h : ∃ u : Fin (Fintype.card J) → PSL2, (∀ i, nativeOpenCapRootWaist B j d L Γ (u i)) ∧
          Pairwise fun i l => ¬cuspConjugate Γ (u i) (u l) := by
        refine ⟨fun i => a (f.symm i).val,fun i => ?_,
          fun i l hne => hDistinct ((Subtype.val_injective.comp f.symm.injective).ne hne)⟩
        let l := f.symm i
        obtain ⟨p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,hAccept⟩ := ha l.val
        exact ⟨p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,
          hAccept.resolve_left (fun h => l.property ⟨p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,h⟩)⟩
      rw [ite_eq_left h]
    have hSize := Fintype.card_congr (Equiv.sumCompl P)
    have hEq : Fintype.card I + Fintype.card J = m := by
      simpa only [Fintype.card_sum,Fintype.card_fin,I,J] using hSize
    rw [← hEq,Nat.cast_add]
    exact add_le_add hCount₁ hCount₂
  · exact zero_le

/-- An actual cap omitted by the Fricke test or the depth cut contributes
at most the sum of the two individually observed errors. -/
theorem native_open_cap_root_omission_le_sum {Q : CofiniteSurfaceGroup} {k : ℕ}
    (R : PeripheralSystem Q.val k) (Z : Set (Fin k)) (σ : Set (TotalModuli R Z))
    (j : ℕ) (d L t : ℝ) (Γ : SurfaceGroup) :
    nativeOpenCapRootCount (fun p => ¬(groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧
      ¬waistSideDeepCusp p t)) j d L Γ ≤
      nativeOpenCapRootCount (fun p => ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p)) j d L Γ +
        nativeOpenCapRootCount (fun p => waistSideDeepCusp p t) j d L Γ := by
  classical
  have hImp (p : WaistSideRoot) (h : ¬(groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧
      ¬waistSideDeepCusp p t)) :
      ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∨ waistSideDeepCusp p t := by
    by_cases hP : groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p)
    · exact Or.inr (not_not.mp fun hQ => h ⟨hP,hQ⟩)
    · exact Or.inl hP
  exact (nativeOpenCapRootCount_mono hImp j d L Γ).trans (nativeOpenCapRootCount_or_le_add _ _ j d L Γ)

/-- The kept and discarded root incidences dominate the unscreened actual
count, and every kept cap already contributes to the actual count. -/
theorem nativeOpenCapRootCount_screen_bounds (accepts : WaistSideRoot → Prop)
    (j : ℕ) (d L : ℝ) (Γ : SurfaceGroup) :
    nativeOpenCapRootCount accepts j d L Γ ≤ nativeOpenCapRootCount (fun _ => True) j d L Γ ∧
    nativeOpenCapRootCount (fun _ => True) j d L Γ ≤ nativeOpenCapRootCount accepts j d L Γ +
      nativeOpenCapRootCount (fun p => ¬accepts p) j d L Γ := by
  classical
  refine ⟨nativeOpenCapRootCount_mono (fun _ _ => trivial) j d L Γ,?_⟩
  exact (nativeOpenCapRootCount_mono (fun p _ => em (accepts p)) j d L Γ).trans
    (nativeOpenCapRootCount_or_le_add _ _ j d L Γ)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
