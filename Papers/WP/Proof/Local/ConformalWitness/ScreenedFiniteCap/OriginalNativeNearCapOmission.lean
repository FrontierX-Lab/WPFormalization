import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeRootedCapOmission
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyWaistCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicSideArea

/-! The marked finite cap on a true nearby unoriented waist, independent
of whether the observed root is in the cap. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WordGraphBorel
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.NativeCoreDeck
open WP.V5.Stage1
open WP.V5.Local.AxisIntersection WP.V5.Local.WindowGroup WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

private theorem native_nearby_cap_probe_dense (accepts : SurfaceGroup → Prop) (j : ℕ) (d L : ℝ) (Γ : SurfaceGroup) (a : PSL2)
    (D : Set ℍ) (hD : Dense D) (h : ∃ x, nativeOpenCapRootWaistAt (fun q => accepts (waistSideGroup q)) j d L x Γ a) :
    ∃ x ∈ D, nativeOpenCapRootWaistAt (fun q => accepts (waistSideGroup q)) j d L x Γ a := by
  obtain ⟨x,p,hRoot,hPrim,hSimple,hSep,hLen,hC,hArea,hMask⟩ := h
  obtain ⟨y,hy,hyD⟩ := hD.inter_open_nonempty _ (isOpen_waistLiftSide p)
    ⟨p.val.2,mem_connectedComponentIn p.property.2.2⟩
  have hyO : y ∉ translatedAxis p.val.1.1 p.val.1.2 := connectedComponentIn_subset _ _ hy
  let q : WaistSideRoot := ⟨(p.val.1,y),p.property.1,p.property.2.1,hyO⟩
  have hGroupPair : q.val.1 = (Γ,a) := congrArg Prod.fst hRoot
  have hSide : waistLiftSide q = waistLiftSide p := (connectedComponentIn_eq hy).symm
  have hGroup : waistSideGroup q = waistSideGroup p := by
    apply Subtype.ext
    apply WP.V5.Local.WindowGroup.states_eq_of_groups_eq
    change (MulAction.stabilizer (Deck p.val.1.1) (waistLiftSide q)).map p.val.1.1.val.group.subtype =
      (MulAction.stabilizer (Deck p.val.1.1) (waistLiftSide p)).map p.val.1.1.val.group.subtype
    rw [hSide]
  have hSep' : waistSeparates q := by
    obtain ⟨z,hz,hNot⟩ := hSep
    refine ⟨z,hz,?_⟩
    rintro ⟨b,hb,hBQ⟩
    apply hNot
    refine ⟨b,hb,?_⟩
    apply (clearWaistChord_iff_lift_component p.val.1.1 p.val.1.2 p.property.2.1 p.val.2 (b • z)).mpr
    change b • z ∈ waistLiftSide p
    rw [←hSide]
    exact (clearWaistChord_iff_lift_component p.val.1.1 p.val.1.2 p.property.2.1 y (b • z)).mp hBQ
  let : DiscreteTopology (Deck p.val.1.1) := p.val.1.1.property.1
  let l := CoherentLift.classicalLift (Deck p.val.1.1) p.val.1.1.property.2
  refine ⟨y,hyD,q,Prod.ext hGroupPair rfl,hPrim,hSimple,hSep',hLen,hGroup.symm ▸ hC,?_,?_⟩
  · rw [waistOpenSideArea_eq_of_shared_side q p l l hSide hGroup]
    exact hArea
  · change accepts (waistSideGroup q)
    rw [hGroup]
    exact hMask

/-- A literal nearby waist with an actual fixed-type planar side selected
by an intrinsic subgroup test. -/
def nativeNearbyCapWaist (accepts : SurfaceGroup → Prop) (j : ℕ) (d L r : ℝ) (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  nearbySimpleWaist r d L Γ a ∧ ∃ x : ℍ, nativeOpenCapRootWaistAt (fun q => accepts (waistSideGroup q)) j d L x Γ a

theorem measurableSet_nativeNearbyCapWaist
    (accepts : SurfaceGroup → Prop) (hAccept : MeasurableSet {K | accepts K}) (j : ℕ) (d L r : ℝ) :
    MeasurableSet {p : SurfaceGroup × PSL2 | nativeNearbyCapWaist accepts j d L r p.1 p.2} := by
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense ℍ
  let : Countable D := hD.to_subtype
  let V : Set (SurfaceGroup × PSL2) :=
    ⋃ x : D, {q | nativeOpenCapRootWaistAt (fun q => accepts (waistSideGroup q)) j d L x.val q.1 q.2}
  have hMask : MeasurableSet {p : WaistSideRoot | accepts (waistSideGroup p)} :=
    hAccept.preimage measurable_waistSideGroup
  have hV : MeasurableSet V := MeasurableSet.iUnion fun x =>
    measurableSet_nativeOpenCapRootWaistAt (fun q => accepts (waistSideGroup q)) hMask j d L x.val
  have hEq : {q : SurfaceGroup × PSL2 | nativeNearbyCapWaist accepts j d L r q.1 q.2} =
      {q : SurfaceGroup × PSL2 | nearbySimpleWaist r d L q.1 q.2} ∩ V := by
    ext q
    change (nearbySimpleWaist r d L q.1 q.2 ∧ ∃ x : ℍ, nativeOpenCapRootWaistAt (fun q => accepts (waistSideGroup q)) j d L x q.1 q.2) ↔
      nearbySimpleWaist r d L q.1 q.2 ∧ q ∈ V
    apply and_congr_right
    intro _
    constructor
    · intro h
      obtain ⟨x,hx,h⟩ := native_nearby_cap_probe_dense accepts j d L q.1 q.2 D hDense h
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,h⟩
    · intro h
      obtain ⟨x,h⟩ := mem_iUnion.mp h
      exact ⟨x.val,h⟩
  rw [hEq]
  exact (measurableSet_nearbySimpleWaist r d L).inter hV

/-- The count is over the complete original nearby native waist classes
whose finite cap side has the requested intrinsic subgroup mark. -/
def nativeNearbyCapCount (accepts : SurfaceGroup → Prop) (j : ℕ) (d L r : ℝ) (Γ : SurfaceGroup) : ℝ≥0∞ :=
  ⨆ m : ℕ, if ∃ a : Fin m → PSL2, (∀ i, nativeNearbyCapWaist accepts j d L r Γ (a i)) ∧
    Pairwise fun i l => ¬cuspConjugate Γ (a i) (a l) then (m : ℝ≥0∞) else 0

theorem measurable_nativeNearbyCapCount
    (accepts : SurfaceGroup → Prop) (hAccept : MeasurableSet {K | accepts K}) (j : ℕ) (d L r : ℝ) :
    Measurable (nativeNearbyCapCount accepts j d L r) := by
  unfold nativeNearbyCapCount
  apply Measurable.iSup
  intro m
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_pairwise_waist_witnesses _
    (measurableSet_nativeNearbyCapWaist accepts hAccept j d L r)
  intro Γ a h
  exact h.1.1.1

theorem nativeNearbyCapCount_mono {A B : SurfaceGroup → Prop}
    (h : ∀ p, A p → B p) (j : ℕ) (d L r : ℝ) (Γ : SurfaceGroup) :
    nativeNearbyCapCount A j d L r Γ ≤ nativeNearbyCapCount B j d L r Γ := by
  unfold nativeNearbyCapCount
  refine iSup_mono fun m => ?_
  split_ifs with hA hB hB
  · exact le_rfl
  · exfalso
    apply hB
    obtain ⟨a,ha,hd⟩ := hA
    refine ⟨a,fun i => ?_,hd⟩
    obtain ⟨hNear,x,p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,hAccept⟩ := ha i
    exact ⟨hNear,x,p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,h _ hAccept⟩
  · exact zero_le
  · exact le_rfl

private theorem nativeNearbyCapCount_or_le_add (A B : SurfaceGroup → Prop)
    (j : ℕ) (d L r : ℝ) (Γ : SurfaceGroup) :
    nativeNearbyCapCount (fun p => A p ∨ B p) j d L r Γ ≤
      nativeNearbyCapCount A j d L r Γ + nativeNearbyCapCount B j d L r Γ := by
  classical
  unfold nativeNearbyCapCount
  apply iSup_le
  intro m
  split_ifs with hAB
  · obtain ⟨a,ha,hDistinct⟩ := hAB
    let P (i : Fin m) : Prop := nativeNearbyCapWaist A j d L r Γ (a i)
    let I := {i : Fin m // P i}
    let J := {i : Fin m // ¬ P i}
    let e := Fintype.equivFin I
    let f := Fintype.equivFin J
    have hCount₁ : (Fintype.card I : ℝ≥0∞) ≤
        ⨆ q : ℕ, if ∃ u : Fin q → PSL2, (∀ i, nativeNearbyCapWaist A j d L r Γ (u i)) ∧
          Pairwise fun i l => ¬cuspConjugate Γ (u i) (u l) then (q : ℝ≥0∞) else 0 := by
      apply le_iSup_of_le (Fintype.card I)
      have h : ∃ u : Fin (Fintype.card I) → PSL2, (∀ i, nativeNearbyCapWaist A j d L r Γ (u i)) ∧
          Pairwise fun i l => ¬cuspConjugate Γ (u i) (u l) :=
        ⟨fun i => a (e.symm i).val,fun i => (e.symm i).property,
          fun i l hne => hDistinct ((Subtype.val_injective.comp e.symm.injective).ne hne)⟩
      rw [ite_eq_left h]
    have hCount₂ : (Fintype.card J : ℝ≥0∞) ≤
        ⨆ q : ℕ, if ∃ u : Fin q → PSL2, (∀ i, nativeNearbyCapWaist B j d L r Γ (u i)) ∧
          Pairwise fun i l => ¬cuspConjugate Γ (u i) (u l) then (q : ℝ≥0∞) else 0 := by
      apply le_iSup_of_le (Fintype.card J)
      have h : ∃ u : Fin (Fintype.card J) → PSL2, (∀ i, nativeNearbyCapWaist B j d L r Γ (u i)) ∧
          Pairwise fun i l => ¬cuspConjugate Γ (u i) (u l) := by
        refine ⟨fun i => a (f.symm i).val,fun i => ?_,
          fun i l hne => hDistinct ((Subtype.val_injective.comp f.symm.injective).ne hne)⟩
        let l := f.symm i
        obtain ⟨hNear,x,p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,hAccept⟩ := ha l.val
        exact ⟨hNear,x,p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,
          hAccept.resolve_left (fun h => l.property ⟨hNear,x,p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,h⟩)⟩
      rw [ite_eq_left h]
    have hSize := Fintype.card_congr (Equiv.sumCompl P)
    have hEq : Fintype.card I + Fintype.card J = m := by
      simpa only [Fintype.card_sum,Fintype.card_fin,I,J] using hSize
    rw [← hEq,Nat.cast_add]
    exact add_le_add hCount₁ hCount₂
  · exact zero_le

/-- Pointwise bounds retain the true same closed waist radius when the
intrinsic mark is split into its kept and omitted portions. -/
theorem nativeNearbyCapCount_screen_bounds (accepts : SurfaceGroup → Prop)
    (j : ℕ) (d L r : ℝ) (Γ : SurfaceGroup) :
    nativeNearbyCapCount accepts j d L r Γ ≤ nativeNearbyCapCount (fun _ => True) j d L r Γ ∧
    nativeNearbyCapCount (fun _ => True) j d L r Γ ≤ nativeNearbyCapCount accepts j d L r Γ +
      nativeNearbyCapCount (fun K => ¬accepts K) j d L r Γ := by
  classical
  refine ⟨nativeNearbyCapCount_mono (fun _ _ => trivial) j d L r Γ,?_⟩
  exact (nativeNearbyCapCount_mono (fun K _ => em (accepts K)) j d L r Γ).trans
    (nativeNearbyCapCount_or_le_add _ _ j d L r Γ)

variable {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
  (Z : Set (Fin k)) (σ : Set (TotalModuli R Z))

/-- Original nearby waist with an actual cap outside the compact mark. -/
abbrev nativeNearbyOffFrickeWaist := nativeNearbyCapWaist
  (fun K => ¬groupInIntrinsicFrickeScreen R Z σ K)

theorem measurableSet_nativeNearbyOffFrickeWaist
    {m : ℕ} (b : Fin m → Deck Q.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (j : ℕ) (d L r : ℝ) :
    MeasurableSet {p : SurfaceGroup × PSL2 | nativeNearbyOffFrickeWaist R Z σ j d L r p.1 p.2} :=
  measurableSet_nativeNearbyCapWaist _
    (measurableSet_groupInIntrinsicFrickeScreen R Z σ b hb hσ).compl j d L r

/-- Original nearby waist count outside the compact Fricke mark. -/
abbrev nativeNearbyOffFrickeCapCount := nativeNearbyCapCount
  (fun K => ¬groupInIntrinsicFrickeScreen R Z σ K)

theorem measurable_nativeNearbyOffFrickeCapCount
    {m : ℕ} (b : Fin m → Deck Q.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (j : ℕ) (d L r : ℝ) :
    Measurable (nativeNearbyOffFrickeCapCount R Z σ j d L r) :=
  measurable_nativeNearbyCapCount _
    (measurableSet_groupInIntrinsicFrickeScreen R Z σ b hb hσ).compl j d L r

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
