import Papers.WP.Proof.Tight.JointCuspMask
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalOrbifoldTopology
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalFrickeOrbifoldMeasure
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel
import Papers.WP.Proof.External.BuddLionsTightIntegration

/-! Exact protected tests for arbitrary free lengths, their WP kernels on
the mixed faces, and the original ordinary-cut weighting. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightCutKernel
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

open PrunedWeights WP.V5.Local.BorderedWP

section Marked
variable {R : CofiniteSurfaceGroup} {n m g p k : ℕ} {P : PeripheralSystem R.val n}
  {f : Equiv.Perm (Fin n)} {A : Fin n → ℝ}

open CuspMask (rename cap)

def test (e : Fin m ≃ Fin n) (p : ℕ) (x : MarkedClass P A) : Prop :=
  ∀ i, i.val < p → ∀ c : Cycle P,
    CuspDefect.projection (rename P e) p c.val =
      CuspDefect.projection (rename P e) p (boundary P (e i)).val →
    cycleLength x c ≤ A (e i) → c = boundary P (e i)

lemma relabel (a : PeripheralRelabelling P f) (e d : Fin m ≃ Fin n)
    (he : ∀ i, f (e i) = d i) (p : ℕ) (ρ : MarkedRepresentation P A) :
    test e p (toMarkedClass (a.move P A ρ)) ↔ test d p (toMarkedClass ρ) := by
  have hb (i) : CuspTransfer.move a (boundary P (e i)) = boundary P (d i) := by
    rw [CuspTransfer.move_peripheral, he]
  have heq (i) : (A ∘ f) (e i) = A (d i) := congrArg A (he i)
  constructor
  · intro h i hi c hc hl
    let b := CuspTransfer.move (a.symm P) c
    have hback : CuspTransfer.move a b = c := CuspTransfer.back (a.symm P) c
    have hh : b = boundary P (e i) := by
      refine h i hi b ((cap a e d he p b _).mpr ?_) ?_
      · rwa [hback, hb]
      · rwa [heq, CuspTransfer.length, hback]
    exact hback.symm.trans ((congrArg (CuspTransfer.move a) hh).trans (hb i))
  intro h i hi c hc hl
  rw [heq] at hl
  have h' := (cap a e d he p c _).mp hc
  rw [hb] at h'
  rw [CuspTransfer.length] at hl
  have h'' := (h i hi _ h' hl).trans (hb i).symm
  have ht := congrArg (CuspTransfer.move (a.symm P)) h''
  rwa [CuspTransfer.back, CuspTransfer.back] at ht

lemma invariant (e : Fin m ≃ Fin n) (p : ℕ) (x y : MarkedClass P A)
    (h : forgetMarking P A x = forgetMarking P A y) :
    test e p x ↔ test e p y := by
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  obtain ⟨τ, rfl⟩ := Quot.exists_rep y
  obtain ⟨a, ha, z, hz⟩ := (bordered_toModuli_eq_iff_markingOrbit P A ρ τ).mp h
  obtain ⟨F, hF, hE⟩ := ha.2
  let r : PeripheralRelabelling P 1 :=
    { deck := a
      peripheral := fun i => by
        obtain ⟨b, hb⟩ := ha.1 i
        exact ⟨b, Or.inl hb⟩
      lift := F
      lift_isotopy := hF
      lift_equivariant := hE }
  have hk : toMarkedClass (r.move P A ρ) = toMarkedClass τ :=
    Quot.sound ⟨z, hz⟩
  change test e p (toMarkedClass ρ) ↔ test e p (toMarkedClass τ)
  rw [← hk]
  exact (relabel r e e (fun _ => rfl) p ρ).symm

end Marked

variable {n m g p k : ℕ}
variable (hn : Stable g n) (A : Fin n → ℝ) (hA : ∀ j, 0 ≤ A j)

local notation "S₀" => (W₀).typeData g n hn
local notation "P₀" => (S₀).referencePeripheral

def region (e : Fin m ≃ Fin n) (p : ℕ) : Set (actualWPModuli g n A) :=
  {X | test e p (marking g n A X)}

lemma read (e : Fin m ≃ Fin n) (p : ℕ) (x : MarkedClass (P₀) A) :
    (actualWPStableModuliEquiv g n A hn hA).symm (forgetMarking (P₀) A x) ∈
      region A e p ↔ test e p x := by
  let S := actualWPStableModuliEquiv g n A hn hA
  let X := S.symm (forgetMarking (P₀) A x)
  have hh : forgetMarking (P₀) A (marking g n A X) = S X :=
    (exists_marking g n hn A hA).choose_spec.2 X
  exact invariant e p _ x (hh.trans (S.apply_symm_apply _))

section Measure
include hn hA
set_option maxHeartbeats 1700000 in
-- Keep the original WP quotient, both marked representatives and the native permutation.
theorem permute (f : Equiv.Perm (Fin n)) (p : ℕ) :
    ∃ e : actualWPModuli g n A ≃ᵐ actualWPModuli g n (A ∘ f),
      MeasurePreserving e (actualWPModuliMeasure g n A) (actualWPModuliMeasure g n (A ∘ f)) ∧
      region A f p = e ⁻¹' region (A ∘ f) (Equiv.refl _) p := by
  obtain ⟨Slices, hS⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  obtain ⟨e, a, hM, he⟩ := CuspRelabel.permute hn Slices A hA f
  refine ⟨e, hM, ?_⟩
  ext X
  let S := actualWPStableModuliEquiv g n A hn hA
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (S X)
  have hx : S.symm (toModuli ρ) = X := S.symm_apply_eq.mpr hρ
  have he' := he ρ
  have hB (i) : 0 ≤ (A ∘ f) i := hA (f i)
  rw [(hS g n hn A hA).2, (hS g n hn (A ∘ f) hB).2] at he'
  rw [← hx, mem_preimage]
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun y => y ∈ region (A ∘ f) (Equiv.refl _) p) he'.symm))
  exact (read hn A hA f p (toMarkedClass ρ)).trans
    ((relabel a (Equiv.refl _) f (fun _ => rfl) p ρ).symm.trans
      (read hn _ hB (Equiv.refl _) p (toMarkedClass (a.move _ _ ρ))).symm)

end Measure

lemma region_eq (g : ℕ) (L : Fin p → ℝ) (K : Fin k → ℝ) :
    jointTightRegions.region g p k L K =
      region (g := g) (Fin.append L K) (Equiv.refl _) p := by
  let A := Fin.append L K
  ext X
  let h := wpSlice_admissible X
  let U := actualWPPeripheral g (p + k) h.1
  let x := marking g (p + k) A X
  change (∀ i : Fin p, ∀ c : Cycle U, cappedWord (p := p) (k := k) U c.val =
    cappedWord (p := p) (k := k) U (boundary U (Fin.castAdd k i)).val →
    cycleLength x c ≤ L i → c = boundary U (Fin.castAdd k i)) ↔
      ∀ i : Fin (p + k), i.val < p → ∀ c : Cycle U,
        CuspDefect.projection U p c.val = CuspDefect.projection U p (boundary U i).val →
        cycleLength x c ≤ A i → c = boundary U i
  constructor
  · intro hgood i hi c he hc
    let b : Fin p := ⟨i.val,hi⟩
    refine hgood b c ((projection_eq_capped U _ _).mp he) ?_
    rwa [← Fin.append_left L K b]
  · intro hgood i c he hc
    refine hgood (Fin.castAdd k i) i.isLt c ((projection_eq_capped U _ _).mpr he) ?_
    simpa only [A, Fin.append_left]

theorem measure_region (hs : Stable g n) (hA : ∀ i, 0 ≤ A i)
    (L : Fin p → ℝ) (K : Fin k → ℝ) (e : Fin (p + k) ≃ Fin n)
    (he : A ∘ e = Fin.append L K) :
    MeasurableSet (region (g := g) A e p) ∧
      (actualWPModuliMeasure g n A (region A e p)).toReal =
        tightVolume jointTightRegions g p k L K := by
  have hn' : n = p + k := by simpa using Fintype.card_congr e.symm
  subst n
  obtain ⟨u, hu, hU⟩ := permute hs A hA e p
  have hm : MeasurableSet (region (g := g) (A ∘ e) (Equiv.refl _) p) := by
    rw [he, ← region_eq]
    exact jointTightRegions.measurable_region _ _ _ _ _
  rw [hU, hu.measure_preimage hm.nullMeasurableSet]
  refine ⟨hm.preimage u.measurable, ?_⟩
  rw [he, ← region_eq]
  rfl

section Total

open WP.V5.ActualCutFibres
attribute [local instance] totalRepresentationMeasurable totalRepresentationBorel

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

def rep (ρ : TotalRepresentation P Z) : MarkedRepresentation P ρ.val.1.val :=
  ⟨ρ.val.2, ρ.property⟩

def raw (p : ℕ) : Set (TotalRepresentation P Z) :=
  {ρ | test (Equiv.refl _) p (toMarkedClass (rep P Z ρ))}

theorem measurable_read (c : Cycle P) :
    Measurable (fun ρ : TotalRepresentation P Z =>
      cycleLength (toMarkedClass (rep P Z ρ)) c) := by
  by_cases h : ∃ i, boundary P i = c
  · simp only [cycleLength, dite_eq_left h]
    have h₁ : Continuous (fun ρ : TotalRepresentation P Z => ρ.val.1.val h.choose) :=
      (continuous_apply h.choose).comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))
    exact h₁.measurable
  · let b := (Quot.exists_rep c.val).choose
    simp only [cycleLength, dite_eq_right h]
    change Measurable (fun ρ : TotalRepresentation P Z => physicalLength (ρ.val.2.hom b))
    have h₁ : Continuous (fun ρ : TotalRepresentation P Z => ρ.val.2.hom b) :=
      (continuous_representation_evaluation R b).comp (continuous_snd.comp continuous_subtype_val)
    exact measurable_original_physicalLength.comp h₁.measurable

theorem measurable_raw (p : ℕ) : MeasurableSet (raw P Z p) := by
  classical
  change MeasurableSet {ρ : TotalRepresentation P Z |
    ∀ i : Fin n, i.val < p → ∀ c : Cycle P, CuspDefect.projection P p c.val =
      CuspDefect.projection P p (boundary P i).val →
      cycleLength (toMarkedClass (rep P Z ρ)) c ≤ ρ.val.1.val i → c = boundary P i}
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i.val < p
  · simp only [hi, true_implies]
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun c => ?_
    by_cases h : CuspDefect.projection P p c.val = CuspDefect.projection P p (boundary P i).val
    · by_cases he : c = boundary P i
      · simp [he]
      · simp only [h, he, true_implies, imp_false, not_le]
        have h₁ : Continuous (fun ρ : TotalRepresentation P Z => ρ.val.1.val i) :=
          (continuous_apply i).comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val))
        exact measurableSet_lt h₁.measurable (measurable_read P Z c)
    · simp [h]
  · simp [hi]

def total (p : ℕ) : Set (TotalModuli P Z) := totalModuliProjection P Z '' raw P Z p

theorem total_iff (p : ℕ) (ρ : TotalRepresentation P Z) :
    totalModuliProjection P Z ρ ∈ total P Z p ↔ ρ ∈ raw P Z p := by
  refine ⟨?_, fun h => ⟨ρ,h,rfl⟩⟩
  rintro ⟨τ,hτ,he⟩
  obtain ⟨hL,h⟩ := (totalModuliProjection_eq_iff P Z τ ρ).mp he
  obtain ⟨⟨L,σ⟩,hσ⟩ := τ
  obtain ⟨⟨K,θ⟩,hθ⟩ := ρ
  change L = K at hL
  subst K
  let u : MarkedRepresentation P L.val := ⟨σ,hσ⟩
  let v : MarkedRepresentation P L.val := ⟨θ,hθ⟩
  exact (invariant (Equiv.refl _) p (toMarkedClass u) (toMarkedClass v)
    ((bordered_toModuli_eq_iff_markingOrbit P L.val u v).mpr h)).mp hτ

theorem measurable_total (M : GeometricMarkingGroup P) (p : ℕ) :
    MeasurableSet (total P Z p) := by
  let _ := actual_totalRepresentation_standardBorel R P Z
  let _ := actual_totalMarkedFricke_secondCountableTopology P Z
  let _ := actual_totalModuli_t2Space_of_proper_action P Z M
    (actual_total_marking_properlyDiscontinuous P Z M)
  let _ : SecondCountableTopology (TotalModuli P Z) :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      (show IsOpenQuotientMap (totalForgetMarking P Z) from
      ⟨surjective_totalForgetMarking P Z,continuous_totalForgetMarking P Z,
        isOpenMap_totalForgetMarking P Z⟩)
  have h := (measurable_totalQuotientProjection P Z).map_measurableSpace_eq
    (surjective_totalQuotientProjection P Z)
  change @MeasurableSet _ (borel (TotalModuli P Z)) (total P Z p)
  rw [← h]
  change MeasurableSet (totalModuliProjection P Z ⁻¹' total P Z p)
  rw [show totalModuliProjection P Z ⁻¹' total P Z p = raw P Z p from
    Set.ext (total_iff P Z p)]
  exact measurable_raw P Z p

end Total

section Kernel

variable (Z : Set (Fin n))

theorem face_measurable (hn : Stable g n) (p : ℕ) :
    Measurable (fun L : LengthFace n Z =>
      (actualWPModuliMeasure g n L.val (region L.val (Equiv.refl _) p)).toReal) := by
  obtain ⟨D,hD⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  let J := D.joint g n hn Z
  let S := (W₀).typeData g n hn
  let P := actualWPPeripheral g n hn
  let C := total P Z p
  have hC : MeasurableSet C := measurable_total P Z S.markingGroup p
  have he (L : LengthFace n Z) :
      J.kernel L C = actualWPModuliMeasure g n L.val (region L.val (Equiv.refl _) p) := by
    let e := actualWPStableModuliEquiv g n L.val hn L.nonnegative
    have hμ : (D.typeSource g n hn).family.measure L.val L.nonnegative =
        (actualWPModuliMeasure g n L.val).map e :=
      (hD _ _ hn L.val L.nonnegative).1.trans
        (map_actualWPStableModuliEquiv g n L.val hn L.nonnegative).symm
    refine (Measure.map_apply (μ := (D.typeSource g n hn).family.measure L.val L.nonnegative)
      (measurable_moduliSlice P L) hC).trans ?_
    rw [hμ]
    refine (Measure.map_apply e.measurable (hC.preimage (measurable_moduliSlice P L))).trans ?_
    congr 1
    ext X
    let x := marking g n L.val X
    have hx : forgetMarking P L.val x = e X :=
      (exists_marking g n hn L.val L.nonnegative).choose_spec.2 X
    change moduliSlice P L (e X) ∈ C ↔ test (Equiv.refl _) p x
    rw [← hx]
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
    rw [← hρ]
    exact total_iff P Z p ⟨(L,ρ.val),ρ.property⟩
  simp_rw [← he]
  exact (J.kernel.measurable_coe hC).ennreal_toReal

theorem volume_measurable (hn : Stable g n) (p : ℕ) :
    Measurable (fun A : Fin n → ℝ =>
      (actualWPModuliMeasure g n A (region A (Equiv.refl _) p)).toReal) := by
  classical
  let U := {A : Fin n → ℝ | ∀ i, 0 ≤ A i}
  let V (Z : Set (Fin n)) := {A : Fin n → ℝ | ∀ i, (i∈Z → A i=0) ∧ (i∉Z → 0<A i)}
  let f := fun A : Fin n → ℝ =>
    (actualWPModuliMeasure g n A (region A (Equiv.refl _) p)).toReal
  have hU : MeasurableSet U := by
    unfold U
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  change Measurable f
  intro s hs
  have he : f ⁻¹' s = (Uᶜ ∩ (fun _ => (0:ℝ)) ⁻¹' s) ∪
      ⋃ Z : Set (Fin n), Subtype.val '' ((V Z).domRestrict f ⁻¹' s) := by
    ext A
    by_cases h : A ∈ U
    · have h₀ : A ∈ V {i | A i = 0} := fun i =>
        ⟨id,fun hi => lt_of_le_of_ne (h i) (Ne.symm hi)⟩
      refine ⟨fun ha => Or.inr (mem_iUnion.mpr ⟨_,⟨A,h₀⟩,ha,rfl⟩), ?_⟩
      rintro (he|he)
      · exact (he.1 h).elim
      · obtain ⟨Z,⟨A,hA⟩,ha,rfl⟩ := mem_iUnion.mp he
        exact ha
    · have h₀ : f A = 0 := by
        unfold f
        rw [eq_empty_of_forall_notMem (s := region (g := g) A (Equiv.refl _) p)
          (fun X _ => h (wpSlice_admissible X).2), measure_empty, ENNReal.toReal_zero]
      refine ⟨fun ha => Or.inl ⟨h, h₀ ▸ (show f A ∈ s from ha)⟩, ?_⟩
      rintro (he|he)
      · exact show f A ∈ s from h₀.symm ▸ (show (0:ℝ) ∈ s from he.2)
      · obtain ⟨Z,⟨A,hA⟩,ha,rfl⟩ := mem_iUnion.mp he
        exact ha
  rw [he]
  exact (hU.compl.inter (measurable_const hs)).union (MeasurableSet.iUnion fun Z =>
    (WP.V5.ActualCutFibres.measurableSet_lengthFace n Z).subtype_image
      (face_measurable Z hn p hs))

theorem tight_measurable (hs : Stable g p) (K : Fin k → ℝ) :
    Measurable (fun L : Fin p → ℝ => tightVolume jointTightRegions g p k L K) := by
  have hn : Stable g (p + k) := by unfold Stable at *; omega
  have ha : Measurable (fun L : Fin p → ℝ => Fin.append L K) := by
    apply measurable_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact measurable_pi_apply i
    | right i => simp only [Fin.append_right]; exact measurable_const
  simp_rw [tightVolume, region_eq]
  exact (volume_measurable hn p).comp ha

end Kernel

variable {r : ℕ} (D : MulticurveCutData p r)

theorem measurable (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (L : Fin p → ℝ) (K : Fin k → ℝ) :
    Measurable (fun x => D.tightCutKernel jointTightRegions L K x) := by
  unfold MulticurveCutData.tightCutKernel
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_prod _ fun c _ => ?_
  refine (tight_measurable (hs c) (D.assignedLengths a K c)).comp ?_
  apply measurable_pi_iff.mpr
  intro i
  unfold MulticurveCutData.tightProtectedLengths
  cases (Fintype.equivFin (D.Boundary c)).symm i with
  | inl j => exact measurable_const
  | inr e => exact measurable_pi_apply e.val.1

theorem coefficient_pos : 0 < (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ :=
  ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

theorem coefficient_le_one : (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ ≤ 1 := by
  have h : (1 : ℝ≥0∞) ≤ D.orientationStabilizerIndex := by
    exact_mod_cast (show 1 ≤ D.orientationStabilizerIndex from D.orientationStabilizerIndex_pos)
  exact ENNReal.inv_le_one.mpr h

theorem coefficient_eq_of_one (h : D.components = 1) :
    (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞)^r)⁻¹ := by
  have hi : ∀ b, D.FlipPreserves b := by
    have : Subsingleton (Fin D.components) := by rw [h]; infer_instance
    exact fun b => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => Subsingleton.elim _ _⟩
  let e : {b : Fin r → Bool // D.FlipPreserves b} ≃ (Fin r → Bool) :=
    ⟨Subtype.val, fun b => ⟨b,hi b⟩, fun _ => rfl, fun _ => rfl⟩
  rw [MulticurveCutData.orientationStabilizerIndex, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

end WP.V5.GenuineChildCut.TightCutKernel
end
