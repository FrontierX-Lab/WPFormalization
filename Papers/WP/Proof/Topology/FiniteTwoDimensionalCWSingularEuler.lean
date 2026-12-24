import Papers.WP.Proof.Topology.ClassicalCWOneSkeletonNativeGraph
import Papers.WP.Proof.Topology.RationalRelativeDiskEulerStep
import Papers.WP.Proof.Geometry.ActualCoreSingularEulerArea
import Papers.WP.Proof.External.ShortSurfaceEulerGeometry
import Papers.WP.Proof.Geometry.HyperbolicQuotientSurface

set_option backward.isDefEq.respectTransparency false
noncomputable section
universe v
open Set Metric _root_.Topology CategoryTheory CategoryTheory.Limits
open Topology CWComplex
attribute [local instance] Classical.propDecidable

namespace WP.Topology.RationalClassicalCW

variable {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] [T2Space X]
local instance instDecidableEqCellEmptyCollectionSetOfNatNat_wPFormalization : DecidableEq (cell C 2) := Classical.decEq _

/-- A finite stage uses the original closed two-cells, with the original one-skeleton. -/
def finiteStage (T : Finset (cell C 2)) : Set X :=
  (skeleton C 1 : Set X) ∪ ⋃ e ∈ T, closedCell 2 e

lemma finiteStage_empty : finiteStage C ∅ = (skeleton C 1 : Set X) := by
  simp [finiteStage]

lemma finiteStage_insert (T : Finset (cell C 2)) (e : cell C 2) :
    finiteStage C (insert e T) = finiteStage C T ∪ closedCell 2 e := by
  classical
  ext x
  simp only [finiteStage, mem_union, mem_iUnion, Finset.mem_insert]
  aesop

lemma finiteStage_subset_insert (T : Finset (cell C 2)) (e : cell C 2) :
    finiteStage C T ⊆ finiteStage C (insert e T) := by
  rw [finiteStage_insert]
  exact subset_union_left

lemma finiteStage_disjoint (T : Finset (cell C 2)) (e : cell C 2) (he : e ∉ T) :
    Disjoint (finiteStage C T) (openCell 2 e) := by
  rw [finiteStage, disjoint_union_left, disjoint_iUnion_left]
  refine ⟨disjoint_skeleton_openCell (by norm_num : (1 : ℕ∞) < (2 : ℕ)), ?_⟩
  intro j
  rw [disjoint_iUnion_left]
  intro hj
  apply disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
  exact he ((closed_open_fiber C j e hu hv heq.symm).1 ▸ hj)

variable [CWComplex.FiniteType C]
local instance instFiniteCellEmptyCollectionSet_wPFormalization_1 (n : ℕ) : _root_.Finite (cell C n) := CWComplex.FiniteType.finite_cell n

lemma finiteStage_compact (T : Finset (cell C 2)) : IsCompact (finiteStage C T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [finiteStage_empty] using oneSkeleton_compact C
  | @insert e T he ih =>
    rw [finiteStage_insert]
    exact ih.union isCompact_closedCell

/-- The old stage as the genuine subspace of the new stage, not an arbitrary carrier. -/
def previousStage (T : Finset (cell C 2)) (e : cell C 2) : Set ↥(finiteStage C (insert e T)) :=
  Subtype.val ⁻¹' finiteStage C T

def previousStageHomeomorph (T : Finset (cell C 2)) (e : cell C 2) :
    ↥(previousStage C T e) ≃ₜ ↥(finiteStage C T) where
  toFun p := ⟨p.val.val, p.property⟩
  invFun p := ⟨⟨p.val, finiteStage_subset_insert C T e p.property⟩, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

lemma previousStage_compact (T : Finset (cell C 2)) (e : cell C 2) :
    IsCompact (previousStage C T e) := by
  let : CompactSpace ↥(finiteStage C T) := isCompact_iff_compactSpace.mp (finiteStage_compact C T)
  have h : IsCompact (range (fun p : ↥(finiteStage C T) =>
      (⟨p.val, finiteStage_subset_insert C T e p.property⟩ : ↥(finiteStage C (insert e T))))) :=
    isCompact_range (continuous_subtype_val.subtype_mk _)
  convert h using 1
  ext x
  simp only [previousStage, mem_preimage, mem_range, Subtype.ext_iff]
  exact ⟨fun h => ⟨⟨x.val, h⟩, rfl⟩, fun ⟨p, h⟩ => h ▸ p.property⟩

/-- Outside the closed ball an arbitrary center value is used; only ContinuousOn is asserted. -/
def stageCharacteristic (T : Finset (cell C 2)) (e : cell C 2)
    (u : Fin 2 → ℝ) : ↥(finiteStage C (insert e T)) :=
  if hu : u ∈ closedBall 0 1 then
    ⟨map 2 e u, by rw [finiteStage_insert]; exact Or.inr ⟨u, hu, rfl⟩⟩
  else
    ⟨map 2 e 0, by rw [finiteStage_insert]; exact Or.inr (map_zero_mem_closedCell 2 e)⟩

omit [CWComplex.FiniteType C] in
lemma stageCharacteristic_val (T : Finset (cell C 2)) (e : cell C 2)
    (u : Fin 2 → ℝ) (hu : u ∈ closedBall 0 1) :
    (stageCharacteristic C T e u).val = map 2 e u := by
  simp only [stageCharacteristic, dite_eq_left hu]

omit [CWComplex.FiniteType C] in
lemma stageCharacteristic_continuous (T : Finset (cell C 2)) (e : cell C 2) :
    ContinuousOn (stageCharacteristic C T e) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun u : ↥(closedBall (0 : Fin 2 → ℝ) 1) =>
      (⟨map 2 e u, by
        rw [finiteStage_insert]
        exact Or.inr ⟨u, u.property, rfl⟩⟩ : ↥(finiteStage C (insert e T)))) :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn 2 e)).subtype_mk _
  apply hc.congr
  intro u
  apply Subtype.ext
  exact (stageCharacteristic_val C T e u u.property).symm

def finiteStageAttachment (T : Finset (cell C 2)) (e : cell C 2) (he : e ∉ T) :
    RationalRelativeDisk.Attachment ↥(finiteStage C (insert e T)) (previousStage C T e) where
  characteristic := stageCharacteristic C T e
  continuous := stageCharacteristic_continuous C T e
  interior_bijective := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      change (stageCharacteristic C T e u).val ∉ finiteStage C T
      rw [stageCharacteristic_val C T e u (ball_subset_closedBall hu)]
      exact (finiteStage_disjoint C T e he).notMem_of_mem_right ⟨u, hu, rfl⟩
    · intro u hu v hv heq
      apply (map 2 e).injOn (by rwa [source_eq]) (by rwa [source_eq])
      have hh := congrArg Subtype.val heq
      simpa only [stageCharacteristic_val C T e _ (ball_subset_closedBall hu),
        stageCharacteristic_val C T e _ (ball_subset_closedBall hv)] using hh
    · intro x hx
      have hx' : x.val ∉ finiteStage C T := hx
      have hxcell : x.val ∈ closedCell 2 e := by
        have hxstage := (finiteStage_insert C T e).subset x.property
        exact hxstage.resolve_left hx'
      rw [← cellFrontier_union_openCell_eq_closedCell] at hxcell
      have hxopen : x.val ∈ openCell 2 e := hxcell.resolve_left (fun h =>
        hx' (Or.inl (cellFrontier_subset_skeleton 1 e h)))
      obtain ⟨u, hu, heq⟩ := hxopen
      refine ⟨u, hu, Subtype.ext ?_⟩
      rw [stageCharacteristic_val C T e u (ball_subset_closedBall hu)]
      exact heq
  boundary_maps := by
    intro u hu
    change (stageCharacteristic C T e u).val ∈ finiteStage C T
    rw [stageCharacteristic_val C T e u (sphere_subset_closedBall hu)]
    exact Or.inl (cellFrontier_subset_skeleton 1 e ⟨u, hu, rfl⟩)
  covers := by
    apply subset_antisymm (subset_univ _)
    intro x _
    have hx := (finiteStage_insert C T e).subset x.property
    rcases hx with hx | ⟨u, hu, heq⟩
    · exact Or.inl hx
    · exact Or.inr ⟨u, hu, Subtype.ext (by rw [stageCharacteristic_val C T e u hu]; exact heq)⟩

lemma bettiEuler_homeomorph {A D : Type} [TopologicalSpace A] [TopologicalSpace D]
    (e : A ≃ₜ D) : RationalRelativeDisk.bettiEuler A = RationalRelativeDisk.bettiEuler D := by
  unfold RationalRelativeDisk.bettiEuler
  rw [(RationalHomology.homotopyEquivIso e.toHomotopyEquiv 0).toLinearEquiv.finrank_eq,
    (RationalHomology.homotopyEquivIso e.toHomotopyEquiv 1).toLinearEquiv.finrank_eq,
    (RationalHomology.homotopyEquivIso e.toHomotopyEquiv 2).toLinearEquiv.finrank_eq]

set_option maxHeartbeats 0 in
-- The finite-cell induction transports dependent subtype homology through its actual homeomorphisms.
/-- Induction over the actual finite set of original two-cells. -/
theorem finiteStage_homology (T : Finset (cell C 2)) :
    (∀ n, Module.Finite ℚ (RationalHomology.group ↥(finiteStage C T) n)) ∧
    (∀ n, IsZero (RationalHomology.group ↥(finiteStage C T) (n + 3))) ∧
    RationalRelativeDisk.bettiEuler ↥(finiteStage C T) =
      (Nat.card (cell C 0) : ℤ) - Nat.card (cell C 1) + T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    let e := Homeomorph.setCongr (finiteStage_empty C)
    refine ⟨fun n => ?_, fun n => ?_, ?_⟩
    · let := oneSkeleton_finite C n
      exact (RationalHomology.homotopyEquivIso
        e.toHomotopyEquiv n).symm.toLinearEquiv.finiteDimensional
    · exact (oneSkeleton_higher_isZero C (n + 1)).of_iso
        (RationalHomology.homotopyEquivIso e.toHomotopyEquiv (n + 3))
    · rw [bettiEuler_homeomorph e]
      have hz : Module.finrank ℚ (RationalHomology.group ↥(skeleton C 1) 2) = 0 := by
        let : Subsingleton (RationalHomology.group ↥(skeleton C 1) 2) :=
          ModuleCat.isZero_iff_subsingleton.mp (oneSkeleton_higher_isZero C 0)
        exact Module.finrank_zero_of_subsingleton
      have he := oneSkeleton_euler C
      change (Module.finrank ℚ (RationalHomology.group ↥(skeleton C 1) 0) : ℤ) -
        Module.finrank ℚ (RationalHomology.group ↥(skeleton C 1) 1) +
        Module.finrank ℚ (RationalHomology.group ↥(skeleton C 1) 2) = _
      rw [hz]
      simpa using he
  | @insert e T he ih =>
    let c := finiteStageAttachment C T e he
    let hB := previousStage_compact C T e
    let iso := previousStageHomeomorph C T e
    have hf (n : ℕ) : Module.Finite ℚ (RationalHomology.group ↥(previousStage C T e) n) := by
      let := ih.1 n
      exact (RationalHomology.homotopyEquivIso
        iso.toHomotopyEquiv n).symm.toLinearEquiv.finiteDimensional
    have hz (n : ℕ) : IsZero (RationalHomology.group ↥(previousStage C T e) (n + 3)) :=
      (ih.2.1 n).of_iso (RationalHomology.homotopyEquivIso iso.toHomotopyEquiv (n + 3))
    refine ⟨RationalRelativeDisk.total_finite c hB hf,
      RationalRelativeDisk.total_higher_isZero c hB hz, ?_⟩
    rw [RationalRelativeDisk.euler_step c hB hf, bettiEuler_homeomorph iso, ih.2.2,
      Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    ring

section Whole
variable (X : Type) [TopologicalSpace X] [T2Space X]
variable [CWComplex (univ : Set X)] [CWComplex.FiniteType (univ : Set X)]
local instance instFintypeCellUnivEmptyCollectionSet_wPFormalization (n : ℕ) : Fintype (cell (univ : Set X) n) := Fintype.ofFinite _
variable (hdim : ∀ n : ℕ, 3 ≤ n → IsEmpty (cell (univ : Set X) n))

include hdim in
lemma full_finiteStage :
    finiteStage (univ : Set X) (Finset.univ : Finset (cell (univ : Set X) 2)) = univ := by
  classical
  apply subset_antisymm (subset_univ _)
  intro x hx
  have hx' : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), closedCell n j := by
    rw [CWComplex.union]
    exact hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
  obtain ⟨j, hj⟩ := mem_iUnion.mp hn
  rcases n with _ | _ | _ | n
  · exact Or.inl (skeleton_mono (by norm_num : (0 : ℕ∞) ≤ 1)
      (closedCell_subset_skeleton 0 j hj))
  · exact Or.inl (closedCell_subset_skeleton 1 j hj)
  · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  · let := hdim (n + 3) (by omega)
    exact isEmptyElim j

include hdim in
/-- Finite Hausdorff CW complexes of dimension at most two have their true singular Euler count. -/
theorem finite_two_dimensional_singular_euler :
    (∀ n, Module.Finite ℚ (RationalHomology.group X n)) ∧
    (∀ n, IsZero (RationalHomology.group X (n + 3))) ∧
    RationalRelativeDisk.bettiEuler X = (Nat.card (cell (univ : Set X) 0) : ℤ) -
      Nat.card (cell (univ : Set X) 1) + Nat.card (cell (univ : Set X) 2) := by
  classical
  let e := (Homeomorph.setCongr (full_finiteStage X hdim)).trans (Homeomorph.Set.univ X)
  obtain ⟨hf, hz, he⟩ := finiteStage_homology (univ : Set X)
    (Finset.univ : Finset (cell (univ : Set X) 2))
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · let := hf n
    exact (RationalHomology.homotopyEquivIso e.toHomotopyEquiv n).toLinearEquiv.finiteDimensional
  · exact (hz n).of_iso
      (RationalHomology.homotopyEquivIso e.toHomotopyEquiv (n + 3)).symm
  · rw [← bettiEuler_homeomorph e, he]
    simp only [Finset.card_univ, Nat.card_eq_fintype_card]

end Whole
end WP.Topology.RationalClassicalCW

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.External.HyperbolicPacking WP.External.ShortSurfaceEulerGeometry

namespace WP.Topology.RationalActualCellularEuler

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (B : BorderedGeometry.{0, v})
variable (hB : B.surface = WP.Geometry.HyperbolicModel.ActualSurface.quotientSurface Γ hf)

include hB in
/-- Gauss--Bonnet is consumed only on the same genuine full actual quotient. -/
theorem negativeEuler_eq_actual_singular :
    (RationalActualCoreEuler.orbitEuler Γ hf : ℤ) = -(B.negativeEuler : ℤ) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hnonneg : 0 ≤ 2 * Real.pi * (B.negativeEuler : ℝ) := by positivity
  have hg := congrArg ENNReal.toReal B.gauss_bonnet
  rw [ENNReal.toReal_ofReal hnonneg] at hg
  have ha : (B.surface.area univ).toReal =
      -2 * Real.pi * (RationalActualCoreEuler.orbitEuler Γ hf : ℝ) := by
    rw [hB]
    exact RationalActualCoreEuler.toReal_area_euler Γ hf
  rw [ha] at hg
  have he : (RationalActualCoreEuler.orbitEuler Γ hf : ℝ) = -(B.negativeEuler : ℝ) := by
    nlinarith
  exact_mod_cast he

include Γ hf hB in
/-- No existence is asserted for raw BorderedGeometry: its surface must be this actual quotient. -/
theorem surfaceCellularEulerClassics : SurfaceCellularEulerClassics B where
  euler F := by
    have he := (RationalClassicalCW.finite_two_dimensional_singular_euler
      F.Carrier F.dimension_two).2.2
    have hh : RationalRelativeDisk.bettiEuler F.Carrier =
        RationalRelativeDisk.bettiEuler B.surface.Point := by
      unfold RationalRelativeDisk.bettiEuler
      rw [(RationalHomology.homotopyEquivIso F.equivalent 0).toLinearEquiv.finrank_eq,
        (RationalHomology.homotopyEquivIso F.equivalent 1).toLinearEquiv.finrank_eq,
        (RationalHomology.homotopyEquivIso F.equivalent 2).toLinearEquiv.finrank_eq]
    have hs : RationalRelativeDisk.bettiEuler B.surface.Point =
        RationalActualCoreEuler.orbitEuler Γ hf := by
      have aux (S : QuotientSurface.{0})
          (hS : S = ActualSurface.quotientSurface Γ hf) :
          RationalRelativeDisk.bettiEuler S.Point = RationalActualCoreEuler.orbitEuler Γ hf := by
        subst S
        rfl
      exact aux B.surface hB
    change (Nat.card (Topology.RelCWComplex.cell (univ : Set F.Carrier) 0) : ℤ) -
      Nat.card (Topology.RelCWComplex.cell (univ : Set F.Carrier) 1) +
      Nat.card (Topology.RelCWComplex.cell (univ : Set F.Carrier) 2) = _
    rw [← he, hh, hs]
    exact negativeEuler_eq_actual_singular Γ hf B hB

end WP.Topology.RationalActualCellularEuler

