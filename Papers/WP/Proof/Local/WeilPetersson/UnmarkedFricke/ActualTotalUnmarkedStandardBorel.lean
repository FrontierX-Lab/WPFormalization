import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedBorelLengths
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalOrbifoldTopology
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalFrickeOrbifoldMeasure
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! The actual quotient of each properly discontinuous total Fricke face
has a countable Borel choice of marked representatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology MeasureTheory
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))
variable (M : GeometricMarkingGroup P)

/-- The original total moduli face is standard Borel in its actual quotient
Borel structure, using its countable cover by finite stabilizer charts. -/
theorem actual_totalModuli_standardBorelSpace_of_proper_action
    (hProper : letI := actualTotalMarkedAction P Z M
      ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z)) :
    StandardBorelSpace (TotalModuli P Z) := by
  classical
  let X := TotalMarkedClass P Z
  let Y := TotalModuli P Z
  let K := MappingClass P M
  let q : X → Y := totalForgetMarking P Z
  let : MulAction K X := actualTotalMarkedAction P Z M
  let : ProperlyDiscontinuousSMul K X := hProper
  let : ContinuousConstSMul K X := ⟨continuous_actualTotalMarkedMove P Z M⟩
  let : StandardBorelSpace X := actual_totalMarkedFricke_standardBorelSpace P Z
  let : SecondCountableTopology X := actual_totalMarkedFricke_secondCountableTopology P Z
  have hQ : Continuous q := continuous_totalForgetMarking P Z
  have hOpen : IsOpenMap q := isOpenMap_totalForgetMarking P Z
  have hSurj : Surjective q := surjective_totalForgetMarking P Z
  let : T2Space Y := actual_totalModuli_t2Space_of_proper_action P Z M hProper
  let : SecondCountableTopology Y :=
    (show IsOpenQuotientMap q from ⟨hSurj,hQ,hOpen⟩).secondCountableTopology
  let : MeasurableSpace.CountablySeparated Y := inferInstance
  by_cases hNonempty : Nonempty X
  · let : Nonempty X := hNonempty
    obtain ⟨code,hCode⟩ := exists_measurableEmbedding_real X
    choose U hU hx hInv hSep using
      (fun x : X => actual_total_marked_finite_isotropy_neighborhood P Z M hProper x)
    obtain ⟨T,hCount,hCov⟩ := TopologicalSpace.countable_cover_nhds
      (fun x => (hU x).mem_nhds (hx x))
    have hCover (x : X) : ∃ a ∈ T, x ∈ U a := by
      have he : x ∈ ⋃ (a : X) (_ : a ∈ T), U a := hCov.symm ▸ mem_univ x
      obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp he
      exact ⟨a,ha,hxa⟩
    obtain ⟨a,ha,_⟩ := hCover (Classical.choice hNonempty)
    let : Nonempty T := ⟨⟨a,ha⟩⟩
    let : Countable T := hCount.to_subtype
    obtain ⟨j,hj⟩ := exists_surjective_nat T
    let c (i : ℕ) := (j i).val
    let H (i : ℕ) := MulAction.stabilizer K (c i)
    let hFin (i : ℕ) : Finite (H i) := (ProperlyDiscontinuousSMul.finite_stabilizer (c i)).to_subtype
    let V (i : ℕ) := q '' U (c i)
    have hV (i : ℕ) : IsOpen (V i) := hOpen _ (hU (c i))
    let first (i : ℕ) := V i \ ⋃ j < i, V j
    let least (i : ℕ) : Set X := {x | ∀ a : H i, code x ≤ code (a.val • x)}
    let chosen (i : ℕ) := (U (c i) ∩ q ⁻¹' first i) ∩ least i
    let B : Set X := ⋃ i, chosen i
    have hLeast (i : ℕ) : MeasurableSet (least i) := by
      have he : least i = ⋂ a : H i, {x : X | code x ≤ code (a.val • x)} := by
        ext x
        simp [least]
      rw [he]
      exact MeasurableSet.iInter fun a => measurableSet_le hCode.measurable
        (hCode.measurable.comp (continuous_const_smul a.val).measurable)
    have hFirst (i : ℕ) : MeasurableSet (first i) :=
      (hV i).measurableSet.diff (MeasurableSet.iUnion fun j =>
        MeasurableSet.iUnion fun _ : j < i => (hV j).measurableSet)
    have hB : MeasurableSet B := MeasurableSet.iUnion fun i =>
      ((hU (c i)).measurableSet.inter (hQ.measurable (hFirst i))).inter (hLeast i)
    let f : B → Y := q ∘ Subtype.val
    have hF : Measurable f := hQ.measurable.comp measurable_subtype_coe
    have hfSurj : Surjective f := by
      intro y
      obtain ⟨x,he⟩ := hSurj y
      obtain ⟨d,hd,hxd⟩ := hCover x
      obtain ⟨i,hi⟩ := hj ⟨d,hd⟩
      have hci : c i = d := congrArg Subtype.val hi
      have hAny : ∃ i, y ∈ V i := ⟨i,x,hci.symm ▸ hxd,he⟩
      let i := Nat.find hAny
      have hi : y ∈ first i := ⟨Nat.find_spec hAny,fun h => by
        obtain ⟨k,hk,hyk⟩ := mem_iUnion₂.mp h
        exact (Nat.find_min hAny hk) hyk⟩
      obtain ⟨x,hx,he⟩ := hi.1
      obtain ⟨a,_,hMin⟩ := Set.exists_min_image (univ : Set (H i))
        (fun a => code (a.val • x)) (Set.toFinite _) univ_nonempty
      let w := a.val • x
      have hW : w ∈ U (c i) := (hInv (c i) a) ▸ mem_image_of_mem _ hx
      have he' : q w = y := by
        exact ((actual_totalForgetMarking_eq_iff_orbit P Z M x w).mpr ⟨a.val,rfl⟩).symm.trans he
      have hL : w ∈ least i := by
        intro b
        exact (hMin (b*a) (mem_univ _)).trans_eq (congrArg code (mul_smul b.val a.val x))
      have hwFirst : w ∈ q ⁻¹' first i := by
        change q w ∈ first i
        rwa [he']
      exact ⟨⟨w,mem_iUnion.mpr ⟨i,⟨hW,hwFirst⟩,hL⟩⟩,he'⟩
    have hfInj : Injective f := by
      rintro ⟨x,hX⟩ ⟨y,hY⟩ hf
      change q x = q y at hf
      obtain ⟨i,hi⟩ := mem_iUnion.mp hX
      obtain ⟨j,hj⟩ := mem_iUnion.mp hY
      have he : i = j := by
        rcases lt_trichotomy i j with h| h | h
        · exact (hj.1.2.2 (mem_iUnion₂.mpr ⟨i,h,hf ▸ hi.1.2.1⟩)).elim
        · exact h
        · exact (hi.1.2.2 (mem_iUnion₂.mpr ⟨j,h,hf.symm ▸ hj.1.2.1⟩)).elim
      subst j
      obtain ⟨a,ha⟩ := (actual_totalForgetMarking_eq_iff_orbit P Z M x y).mp hf
      change a • x = y at ha
      have hStab : a • c i = c i := by
        by_contra h
        exact (hSep (c i) a h).le_bot ⟨⟨x,hi.1.1,ha⟩,hj.1.1⟩
      let a' : H i := ⟨a,hStab⟩
      have hXY := hi.2 a'
      have hYX := hj.2 a'⁻¹
      change code x ≤ code (a • x) at hXY
      change code y ≤ code (a⁻¹ • y) at hYX
      rw [ha] at hXY
      have heInv : a⁻¹ • y = x := by rw [← ha,inv_smul_smul]
      rw [heInv] at hYX
      exact Subtype.ext (hCode.injective (le_antisymm hXY hYX))
    let : StandardBorelSpace B := hB.standardBorel
    let e : B ≃ Y := Equiv.ofBijective f ⟨hfInj,hfSurj⟩
    have hInv : Measurable e.symm := by
      apply (hF.measurableEmbedding hfInj).measurable_comp_iff.mp
      have he : f ∘ e.symm = id := by
        funext y
        exact e.apply_symm_apply y
      rw [he]
      exact measurable_id
    let E : B ≃ᵐ Y := ⟨e,hF,hInv⟩
    exact WP.V5.ActualCutFibres.standardBorel_of_measurableEquiv E.symm
  · let : IsEmpty X := not_nonempty_iff.mp hNonempty
    let : IsEmpty Y := ⟨fun y => let ⟨x,_⟩ := hSurj y; isEmptyElim x⟩
    infer_instance

include M in
/-- The actual unmarked total Fricke face is standard Borel for the
original finite-chart topology and the actual geometric marking group. -/
theorem actual_totalModuli_standardBorelSpace : StandardBorelSpace (TotalModuli P Z) :=
  actual_totalModuli_standardBorelSpace_of_proper_action P Z M
    (actual_total_marking_properlyDiscontinuous P Z M)

end WP.V5.Local.BorderedSource
