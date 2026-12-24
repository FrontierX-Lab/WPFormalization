import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualProjClosedComponentAvoidance

/-! A common generated degree contains an actual covering pencil over a
local affine base whose closed fibre is a Noetherian curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R : Type} [fieldK : Field K] [infiniteK : Infinite K] [CommRing R]
    [algebraKR : Algebra K R]
    {X : Scheme.{0}} {ι : Type} (p : X ⟶ Spec (CommRingCat.of R))
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev V {d : ℕ} (s : actualZariskiLinePowerSections O u d) :=
  actualZariskiLinePowerSections_nonvanishing O u s

set_option maxHeartbeats 2300000 in
-- The kernel of each point evaluation is taken over the actual infinite ground field.
include p fieldK infiniteK algebraKR in
/-- One original section is simultaneously nonvanishing at finitely many
points whenever that degree contains some nonvanishing section at each point. -/
theorem exists_actualZariskiLinePowerSection_nonvanishingAtFinitePoints
    {I : Type} [Finite I] (x : I → X) {d : ℕ} (hd : 0 < d)
    (hu : ∀ i j, IsUnit (u i j))
    (h : ∀ i, ∃ s : actualZariskiLinePowerSections O u d, x i ∈ V O u s) :
    ∃ s : actualZariskiLinePowerSections O u d, ∀ i, x i ∈ V O u s := by
  let W := actualZariskiLineSectionProj_generatedOpen O u
  let φ := actualZariskiLineSectionProj_generatedMap O u hu
  let E := actualAffineSectionRing_gradeInclusion p O u d
  have hW (i : I) : x i ∈ W := by
    obtain ⟨s, hs⟩ := h i
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hs
    exact Opens.mem_iSup.mpr ⟨(⟨d, ⟨s, hd⟩⟩, j), hj⟩
  let y (i : I) : Proj (actualZariskiLineSectionRing_grade O u) := φ ⟨x i, hW i⟩
  have hOpen (i : I) (s : actualZariskiLinePowerSections O u d) :
      y i ∈ Proj.basicOpen (actualZariskiLineSectionRing_grade O u) (E s) ↔ x i ∈ V O u s := by
    let z : W := ⟨x i, hW i⟩
    have eq := actualZariskiLineSectionProj_generatedMap_preimage O u s hd hu
    exact Iff.of_eq (congrArg (fun U : W.toScheme.Opens => z ∈ U) eq)
  let A := actualAffineSectionRing p O u
  let M := actualAffinePowerSections p O u d
  let : Module K M := Module.compHom M (algebraMap K R)
  let J (i : I) : Ideal A := (y i).asHomogeneousIdeal.toIdeal
  let bad (i : I) : Submodule K M :=
    { carrier := {s | E s ∈ J i}
      zero_mem' := by change E 0 ∈ J i; rw [map_zero]; exact (J i).zero_mem
      add_mem' := by
        intro s t hs ht
        change E (s + t) ∈ J i
        rw [map_add]
        exact (J i).add_mem hs ht
      smul_mem' := by
        intro a s hs
        change E ((algebraMap K R a) • s) ∈ J i
        rw [map_smul, Algebra.smul_def]
        exact (J i).mul_mem_left _ hs }
  have hBad (i : I) : bad i ≠ ⊤ := by
    obtain ⟨s, hs⟩ := h i
    intro eq
    have hs' : s ∈ bad i := by
      rw [eq]
      exact (by simp : (show M from s) ∈ (⊤ : Submodule K M))
    have hn := (hOpen i s).mpr hs
    rw [Proj.mem_basicOpen] at hn
    exact hn hs'
  obtain ⟨s, hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hBad
  refine ⟨s, fun i => (hOpen i s).mp ?_⟩
  rw [Proj.mem_basicOpen]
  exact hs i

include p fieldK infiniteK algebraKR in
private theorem exists_section_meeting_components
    {Y : Type} [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y]
    (f : Y → X) {d : ℕ} (hd : 0 < d) (hu : ∀ i j, IsUnit (u i j))
    (h : ∀ y, ∃ s : actualZariskiLinePowerSections O u d, f y ∈ V O u s) :
    ∃ s : actualZariskiLinePowerSections O u d, ∀ C ∈ irreducibleComponents Y,
      ∃ y ∈ C, f y ∈ V O u s := by
  let : Finite (irreducibleComponents Y) :=
    (NoetherianSpace.finite_irreducibleComponents (α := Y)).to_subtype
  let x (C : irreducibleComponents Y) := (genericPoints.ofComponent C).val
  obtain ⟨s, hs⟩ := exists_actualZariskiLinePowerSection_nonvanishingAtFinitePoints
    (K := K) p O u (fun C => f (x C)) hd hu (fun C => h (x C))
  refine ⟨s, fun C hC => ⟨x ⟨C, hC⟩, ?_, hs ⟨C, hC⟩⟩⟩
  exact (genericPoints.isGenericPoint_ofComponent ⟨C, hC⟩).mem

set_option maxHeartbeats 3100000 in
-- The two actual nonvanishing opens cover the closed fibre by dimension reduction.
include fieldK infiniteK algebraKR in
/-- A positive degree already generating on the closed fibre yields two
sections of that same degree whose actual nonvanishing opens cover the curve. -/
theorem exists_actualZariskiLinePowerSection_coveringPencil_of_geometricClosedFibre
    [IsLocalRing R] [IsProper p] {Y : Scheme.{0}} [NoetherianSpace ↥Y]
    (q : Y ⟶ X) (hq : Set.range q = p ⁻¹' {IsLocalRing.closedPoint R})
    {d : ℕ} (hd : 0 < d) (hu : ∀ i j, IsUnit (u i j))
    (hDim : topologicalKrullDim Y ≤ 1)
    (h : ∀ y : Y, ∃ s : actualZariskiLinePowerSections O u d, q y ∈ V O u s) :
    ∃ s t : actualZariskiLinePowerSections O u d, V O u s ⊔ V O u t = ⊤ := by
  obtain ⟨s, hs⟩ := exists_section_meeting_components (K := K) p O u (Y := ↥Y) q hd hu h
  let S : Set Y := (q ⁻¹' (V O u s : Set X))ᶜ
  have hS : IsClosed S := (V O u s).isOpen.isClosed_compl.preimage q.continuous
  have hCut := actualClosedSubspace_dimension_lt_of_noComponent hS hDim (by
    intro C hC hSub
    obtain ⟨z, hz, hzs⟩ := hs C hC
    exact hSub hz hzs)
  have hDimS : topologicalKrullDim S ≤ 0 :=
    ENat.WithBot.lt_add_one_iff.mp (by
      change topologicalKrullDim S < ((Nat.succ 0 : ℕ) : WithBot ℕ∞) at hCut
      simpa only [Nat.cast_succ] using hCut)
  let : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨t, ht⟩ := exists_section_meeting_components (K := K) p O u
    (fun z : S => q z.val) hd hu (fun z => h z.val)
  let T : Set S := ((fun z : S => q z.val) ⁻¹' (V O u t : Set X))ᶜ
  have hT : IsClosed T :=
    (V O u t).isOpen.isClosed_compl.preimage (q.continuous.comp continuous_subtype_val)
  have hCut' := actualClosedSubspace_dimension_lt_of_noComponent hT hDimS (by
    intro C hC hSub
    obtain ⟨z, hz, hzt⟩ := ht C hC
    exact hSub hz hzt)
  have hEmpty (z : T) : False := by
    let C : IrreducibleCloseds T := ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
    have he := Order.krullDim_lt_coe_iff.mp hCut' (RelSeries.singleton _ C)
    exact (Nat.lt_irrefl 0) he
  refine ⟨s, t, top_unique ?_⟩
  intro x _
  by_contra hx
  let D : Set X := ((V O u s ⊔ V O u t : X.Opens) : Set X)ᶜ
  have hD : IsClosed D := (V O u s ⊔ V O u t).isOpen.isClosed_compl
  have hClosed : IsClosed (p '' D) := p.isClosedMap D hD
  have hPoint : IsLocalRing.closedPoint R ∈ p '' D :=
    (IsLocalRing.specializes_closedPoint (p x)).mem_closed hClosed ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hpy⟩ := hPoint
  have hr : y ∈ p ⁻¹' {IsLocalRing.closedPoint R} := hpy
  rw [← hq] at hr
  obtain ⟨z, rfl⟩ := hr
  have hzS : z ∈ S := fun hz => hy (Or.inl hz)
  have hzT : (⟨z, hzS⟩ : S) ∈ T := fun hz => hy (Or.inr hz)
  exact hEmpty ⟨⟨z, hzS⟩, hzT⟩

include fieldK infiniteK algebraKR in
/-- The actual residue fibre is itself a valid input to the same construction. -/
theorem exists_actualZariskiLinePowerSection_coveringPencil_of_closedFibre
    [IsLocalRing R] [IsProper p] [NoetherianSpace ↥(p.fiber (IsLocalRing.closedPoint R))]
    {d : ℕ} (hd : 0 < d) (hu : ∀ i j, IsUnit (u i j))
    (hDim : topologicalKrullDim (p.fiber (IsLocalRing.closedPoint R)) ≤ 1)
    (h : ∀ y : p.fiber (IsLocalRing.closedPoint R),
      ∃ s : actualZariskiLinePowerSections O u d,
        p.fiberι (IsLocalRing.closedPoint R) y ∈ V O u s) :
    ∃ s t : actualZariskiLinePowerSections O u d, V O u s ⊔ V O u t = ⊤ :=
  exists_actualZariskiLinePowerSection_coveringPencil_of_geometricClosedFibre (K := K) p O u
    (p.fiberι (IsLocalRing.closedPoint R)) (p.range_fiberι (IsLocalRing.closedPoint R)) hd hu hDim h

end WP.AlgebraicGeometry.MarkedCurves
