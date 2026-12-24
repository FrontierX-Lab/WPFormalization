import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutCharts

/-! Borel descent through the literal ordered cut quotient, using the
given original marked charts and their finite isotropy. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 900000

open Set Function Filter MeasureTheory _root_.Topology
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource

universe u v w t
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {g n r : ℕ} {hg : Stable g n}
  (S : ClassicalWPTypeSource SB g n hg) (b : Fin r → Deck S.reference.val)

local notation "X" => MarkedClass S.referencePeripheral
local notation "K" => MappingClass S.referencePeripheral S.markingGroup
local notation "J" => referenceOrderedTupleStabilizer S.markingGroup b
local notation "Z" => ReferenceOrderedCutCover S b
local notation "π" => markedToReferenceOrderedCutCover S b
local notation "p" => referenceOrderedCutToOriginal S b

local instance sectionReferenceCutAction : MulAction K X := S.markingAction.action

private theorem marked_point_mem_referenceOrderedCutChart (x : X) :
    ∃ i k, x ∈ referenceOrderedCutChart S i k := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp S.charts.cover (S.q x))
  obtain ⟨y,hy,he⟩ := hi
  have hEq : forgetMarking S.referencePeripheral y = forgetMarking S.referencePeripheral x :=
    S.moduli.injective he
  obtain ⟨k,hk⟩ := (S.markingAction.orbit_fibres y x).mp hEq
  exact ⟨i,k,y,hy,hk⟩

private theorem finite_referenceOrderedCutChart_fibre (i : ℕ) (k : K) (z : Z) :
    (referenceOrderedCutChart S i k ∩ (π) ⁻¹' {z}).Finite := by
  let U := referenceOrderedCutChart S i k
  let G₀ := referenceOrderedCutChartStabilizer S b i k
  rcases Set.eq_empty_or_nonempty (U ∩ (π) ⁻¹' {z}) with h | ⟨x,hx⟩
  · change (U ∩ (π) ⁻¹' {z}).Finite
    rw [h]
    exact Set.finite_empty
  · let _ : Finite G₀ := referenceOrderedCutChartStabilizer_finite S b i k
    apply (Set.finite_range (fun j : G₀ => j.val • x)).subset
    intro y hy
    have hEq : (π) x = (π) y := hx.2.trans hy.2.symm
    obtain ⟨j,hj⟩ := (markedToReferenceOrderedCutCover_fibres S b x y).mp hEq
    have hJ : j ∈ G₀ := by
      by_contra hn
      exact Set.disjoint_left.mp (referenceOrderedCutChart_separated S b i k j hn)
        ⟨x,hx.1,hj⟩ hy.1
    exact ⟨⟨j,hJ⟩,hj⟩

private theorem closed_referenceOrderedCut_fibre (z : Z) :
    IsClosed ((π) ⁻¹' {z}) := by
  let _ : T1Space X := ⟨fun x => by
    have h : S.fn.chart ⁻¹' {S.fn.chart x} = {x} := by
      ext y
      simpa only [mem_preimage,mem_singleton_iff] using S.fn.chart.injective.eq_iff (a := y) (b := x)
    rw [← h]
    exact isClosed_singleton.preimage S.fn.chart.continuous⟩
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i,k,hU⟩ := marked_point_mem_referenceOrderedCutChart S x
  have hClosed := (finite_referenceOrderedCutChart_fibre S b i k z).isClosed
  apply mem_of_superset (((referenceOrderedCutChart_open S i k).sdiff hClosed).mem_nhds ⟨hU,fun h => hx h.2⟩)
  exact fun y hy h => hy.2 ⟨hy.1,h⟩

/-- The original ordered cut quotient is countably separated for its
given Borel structure. -/
theorem countablySeparated_referenceOrderedCutCover :
    MeasurableSpace.CountablySeparated Z := by
  let _ := S.fn.chart.secondCountableTopology
  have hQ := isQuotientMap_markedToReferenceOrderedCutCover S b
  have hOpen : IsOpenQuotientMap (π) :=
    ⟨hQ.surjective,hQ.continuous,isOpenMap_markedToReferenceOrderedCutCover S b⟩
  let _ := hOpen.secondCountableTopology
  let _ : T1Space Z := ⟨fun z => hQ.isClosed_preimage.mp (closed_referenceOrderedCut_fibre S b z)⟩
  infer_instance

/-- Select a marked representative of each literal ordered cut by the
first original marking coset over the given source marked section. -/
theorem exists_measurable_referenceOrderedCut_section :
    ∃ σ : Z → X, Measurable σ ∧ Function.RightInverse σ (π) := by
  classical
  let _ := countablySeparated_referenceOrderedCutCover S b
  let _ : Countable K := S.sourceMarkingGroup_countable
  let _ : Countable (K ⧸ J) := (QuotientGroup.mk_surjective (s := J)).countable
  obtain ⟨e,he⟩ := exists_surjective_nat (K ⧸ J)
  obtain ⟨τ,hτM,hτ⟩ := S.exists_measurable_marked_section
  let w (i : ℕ) (z : Z) := (e i).out⁻¹ • τ ((p) z)
  have hW (i : ℕ) : Measurable (w i) :=
    (S.markingAction.continuous (e i).out⁻¹).measurable.comp
      (hτM.comp (measurable_referenceOrderedCutToOriginal S b))
  let B (i : ℕ) : Set Z := {z | (π) (w i z) = z}
  obtain ⟨code,hCode,hCodeInj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  have hB (i : ℕ) : MeasurableSet (B i) := by
    have hEq : B i = ⋂ j : ℕ, {z | code ((π) (w i z)) j = code z j} := by
      ext z
      simp only [mem_iInter,mem_ofPred_eq]
      exact ⟨fun h j => congrArg (fun y => code y j) h,fun h => hCodeInj (funext h)⟩
    rw [hEq]
    refine MeasurableSet.iInter fun j => ?_
    have hEval := (measurable_pi_apply j).comp hCode
    exact measurableSet_eq_fun (hEval.comp ((measurable_markedToReferenceOrderedCutCover S b).comp (hW i))) hEval
  have hAll (z : Z) : ∃ i, z ∈ B i := by
    obtain ⟨c,hc⟩ := referenceOrderedCutCover_exists_coset S b (τ ((p) z)) z (hτ ((p) z)).symm
    obtain ⟨i,rfl⟩ := he c
    exact ⟨i,hc⟩
  let m (z : Z) := Nat.find (hAll z)
  let σ (z : Z) := w (m z) z
  have hM (i : ℕ) : MeasurableSet {z : Z | m z = i} := by
    have hEq : {z : Z | m z = i} = B i \ (⋃ j : Fin i, B j.val) := by
      ext z
      constructor
      · intro hi
        have h := Nat.find_spec (hAll z)
        refine ⟨hi ▸ h,fun h' => ?_⟩
        obtain ⟨j,hj⟩ := mem_iUnion.mp h'
        exact Nat.find_min (hAll z) (hi.symm ▸ j.isLt) hj
      · rintro ⟨hi,hBefore⟩
        have hle : m z ≤ i := Nat.find_min' (hAll z) hi
        refine le_antisymm hle (le_of_not_gt fun hn => ?_)
        exact hBefore (mem_iUnion.mpr ⟨⟨m z,hn⟩,Nat.find_spec (hAll z)⟩)
    rw [hEq]
    exact (hB i).diff (MeasurableSet.iUnion fun j : Fin i => hB j.val)
  refine ⟨σ,fun U hU => ?_,fun z => Nat.find_spec (hAll z)⟩
  have hEq : σ ⁻¹' U = ⋃ i, {z : Z | m z = i} ∩ (w i ⁻¹' U) := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨m z,rfl,hz⟩
    · intro hz
      obtain ⟨i,hi,hU⟩ := mem_iUnion.mp hz
      change m z = i at hi
      change w (m z) z ∈ U
      rwa [hi]
  rw [hEq]
  exact MeasurableSet.iUnion fun i => (hM i).inter (hW i hU)

/-- Every Borel function invariant under the actual ordered stabilizer
descends measurably through the literal cut cover. -/
theorem measurable_referenceOrderedCutLift {Y : Type t} [MeasurableSpace Y] (f : X → Y)
    (hf : ∀ (j : J) (x : X), f (j • x) = f x) (hM : Measurable f) :
    Measurable (referenceOrderedCutLift S b f hf) := by
  obtain ⟨σ,hσ,hr⟩ := exists_measurable_referenceOrderedCut_section S b
  have hEq : referenceOrderedCutLift S b f hf = f ∘ σ := by
    funext z
    calc
      _ = referenceOrderedCutLift S b f hf ((π) (σ z)) :=
        congrArg (referenceOrderedCutLift S b f hf) (hr z).symm
      _ = f (σ z) := referenceOrderedCutLift_marked S b f hf (σ z)
  rw [hEq]
  exact hM.comp hσ

end WP.V5.GenuineChildCut
