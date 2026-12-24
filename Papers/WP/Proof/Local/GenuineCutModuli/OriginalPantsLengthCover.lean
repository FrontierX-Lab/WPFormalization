import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceZeroPantsBound
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFiniteReferencePantsCatalogue
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFinitePantsCoverMass

/-! The actual bounded-cuff pants problem gives a finite physical FN
cover through the genuine marking action and the original measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open MeasureTheory
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.Statements WP.V5.Local.BorderedWP
open WP.V5.BoundaryRelabelProposal
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)

private theorem mappingClassOf_surj
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (M : GeometricMarkingGroup P) :
    Function.Surjective (mappingClassOf P M) := by
  let : M.inner.Normal := M.inner_normal
  exact QuotientGroup.mk'_surjective M.inner

/-- An actual geometric marking that matches the free cuff words gives a
representative with exactly the physical lengths of the specified cuffs. -/
theorem exists_original_measurable_pants_word_matched_lengths
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {M : GeometricMarkingGroup P} (B : BorderedWP.InversePrecompositionAction P L M)
    {D : ReferencePants R P g} (F : MeasurablePhysicalFNCoordinates D L)
    (ρ : BorderedWP.MarkedRepresentation P L) (a : Fin (pantsDimension g n) → PSLAxis R.val)
    (k : MappingClass P M)
    (hk : ∀ i, k • referenceWordClass (D.axis i).deck = referenceWordClass (a i).deck) :
    ∃ x : BorderedWP.MarkedClass P L, BorderedWP.forgetMarking P L x = BorderedWP.toModuli ρ ∧
      ∀ i, (F.chart x).val.1 i = physicalLength (ρ.val.hom (a i).deck) := by
  obtain ⟨s,rfl⟩ := mappingClassOf_surj P M k
  let σ : BorderedWP.MarkedRepresentation P L :=
    ⟨BorderedWP.precompose P L s⁻¹ ρ,B.admissible s⁻¹ ρ⟩
  let x := BorderedWP.toMarkedClass σ
  have hMove : B.action.smul (mappingClassOf P M s⁻¹) (BorderedWP.toMarkedClass ρ) = x :=
    B.on_representatives s⁻¹ ρ
  have hOrbit := (B.orbit_fibres (BorderedWP.toMarkedClass ρ) x).mpr
    ⟨mappingClassOf P M s⁻¹,hMove⟩
  refine ⟨x,hOrbit.symm,?_⟩
  intro i
  rw [F.actualLength σ]
  change physicalLength (ρ.val.hom (s.val ((D.axis i).deck))) = _
  have hm := hk i
  rw [markingClassOf_referenceWordClass,referenceWordClass_eq_iff] at hm
  obtain ⟨c,hc | hc⟩ := hm
  · rw [hc,map_mul,map_mul,map_inv,physicalLength_conjugate]
  · rw [hc,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,physicalLength_inv]

/-- An actual geometric marking that matches the free cuff words gives a
representative with exactly the physical lengths of the specified cuffs. -/
theorem exists_original_pants_word_matched_lengths
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {M : GeometricMarkingGroup P} (B : BorderedWP.InversePrecompositionAction P L M)
    {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)
    (ρ : BorderedWP.MarkedRepresentation P L) (a : Fin (pantsDimension g n) → PSLAxis R.val)
    (k : MappingClass P M)
    (hk : ∀ i, k • referenceWordClass (D.axis i).deck = referenceWordClass (a i).deck) :
    ∃ x : BorderedWP.MarkedClass P L, BorderedWP.forgetMarking P L x = BorderedWP.toModuli ρ ∧
      ∀ i, (F.chart x).val.1 i = physicalLength (ρ.val.hom (a i).deck) :=
  exists_original_measurable_pants_word_matched_lengths B (.ofClassical F) ρ a k hk

/-- Finite projected WP mass follows from the actual bounded geometry,
with only a reference trinion and measured FN charts on the same slice. -/
theorem actual_bordered_mass_finite_of_uniform_reference_pants_bound
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {R₃ : CofiniteSurfaceGroup} {P₃ : PeripheralSystem R₃.val 3}
    (trinion : ReferencePants R₃ P₃ 0) {base : ReferencePants R P g}
    (F : BorderedWP.ClassicalFNCoordinates base L) {M : GeometricMarkingGroup P}
    (B : BorderedWP.InversePrecompositionAction P L M) {ν : Measure (BorderedWP.Moduli P L)}
    (O : BorderedWP.OrbifoldMeasureCharts P F M B ν)
    (Z : BorderedWP.ZeroSliceIdentification P)
    (B₀ : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
    (F₀ : ∀ D : ReferencePants R P g, MeasurablePhysicalFNCoordinates D (fun _ => 0))
    (F' : ∀ D : ReferencePants R P g, MeasurablePhysicalFNCoordinates D L)
    (hVolume : ∀ D, (F' D).measure = BorderedWP.markedFNMeasure F)
    (bound : ℝ)
    (hUniform : ∀ ρ : BorderedWP.MarkedRepresentation P L,
      ∃ a : Fin (pantsDimension g n) → PSLAxis R.val, IsSimpleCut R.val a ∧
        ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ bound) :
    ν Set.univ ≠ ⊤ := by
  obtain ⟨J,hFinite,D,hCat⟩ :=
    exists_finite_original_reference_pants_catalogue_with_trinion R P l base M trinion
  let _ : Finite J := hFinite
  refine actual_bordered_orbifold_measure_finite_of_measurable_pants_cover F O D
    (fun j => F₀ (D j)) (fun j => F' (D j)) Z B₀ (fun _ => bound) (fun j => hVolume (D j)) ?_
  intro q
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep q
  obtain ⟨a,ha,hBound⟩ := hUniform ρ
  obtain ⟨j,k,hk⟩ := hCat a ha
  obtain ⟨y,hy,hRead⟩ := exists_original_measurable_pants_word_matched_lengths B (F' (D j)) ρ a k hk
  exact ⟨j,y,hy,fun i => (hRead i).trans_le (hBound i)⟩

/-- The actual zero-boundary measure is finite from its literal marked
FN charts and quotient atlas, before any identification with an ambient measure. -/
theorem actual_zero_bordered_mass_finite_of_reference_pants
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {R₃ : CofiniteSurfaceGroup} {P₃ : PeripheralSystem R₃.val 3}
    (trinion : ReferencePants R₃ P₃ 0) {base : ReferencePants R P g}
    (F : BorderedWP.ClassicalFNCoordinates base (fun _ => 0)) {M : GeometricMarkingGroup P}
    (B : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
    {ν : Measure (BorderedWP.Moduli P (fun _ => 0))}
    (O : BorderedWP.OrbifoldMeasureCharts P F M B ν)
    (Z : BorderedWP.ZeroSliceIdentification P)
    (F' : ∀ D : ReferencePants R P g, MeasurablePhysicalFNCoordinates D (fun _ => 0))
    (hVolume : ∀ D, (F' D).measure = BorderedWP.markedFNMeasure F) :
    ν Set.univ ≠ ⊤ :=
  actual_bordered_mass_finite_of_uniform_reference_pants_bound l trinion F B O Z B F' F' hVolume _
    (actual_reference_zero_marked_uniform_pants_cut base base.stable l)

universe u v w

variable {P₀ : PsiTheory} {G₀ : WeilPeterssonGeometry.{u, v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u, v, w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {SB : SourceBundle A₀ hc}
  (W₀ : ClassicalWPSource SB) {g n : ℕ} {hg : WP.Stable g n}
  (S : ClassicalWPTypeSource SB g n hg)
  (l : SL2Lift (Deck S.reference.val))
  [lDiscrete : DiscreteTopology l.group] [lFree : IsCancelSMul l.group ℍ]

local notation "Γ" => S.reference.val
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup

include W₀ l lDiscrete lFree in
/-- A uniform geometric length bound on full simple pants cuts suffices
for finite mass of the actual orbifold measure on the original slice. -/
theorem actual_bordered_mass_finite_of_uniform_original_pants_bound
    {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates S.pants L)
    (B : BorderedWP.InversePrecompositionAction P L M) {ν : Measure (BorderedWP.Moduli P L)}
    (O : BorderedWP.OrbifoldMeasureCharts P F M B ν)
    (Z : BorderedWP.ZeroSliceIdentification P)
    (B₀ : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
    (F₀ : ∀ D : ReferencePants S.reference P g, BorderedWP.ClassicalFNCoordinates D (fun _ => 0))
    (F' : ∀ D : ReferencePants S.reference P g, BorderedWP.ClassicalFNCoordinates D L)
    (hVolume : ∀ D, BorderedWP.markedFNMeasure (F' D) = BorderedWP.markedFNMeasure F)
    (bound : ℝ)
    (hUniform : ∀ ρ : BorderedWP.MarkedRepresentation P L,
      ∃ a : Fin (pantsDimension g n) → PSLAxis Γ, IsSimpleCut Γ a ∧
        ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ bound) :
    ν Set.univ ≠ ⊤ :=
  actual_bordered_mass_finite_of_uniform_reference_pants_bound l
    (W₀.typeData 0 3 (by decide)).pants F B O Z B₀
    (fun D => .ofClassical (F₀ D)) (fun D => .ofClassical (F' D)) hVolume bound hUniform

end WP.V5.GenuineChildCut
