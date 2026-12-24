import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMaximalFineCutPants
import Papers.WP.Proof.Local.GenuineCutModuli.ReferencePantsOfActualCut
import Papers.WP.Proof.Geometry.FiniteLabelledPantsDiagrams

/-! Choose one genuine original reference pants system for each realized
finite labelled incidence code. The matching uses actual geometric markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.MarkedReference WP.V5.Local.Statements WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.External.MulticurveCutData

section ReferenceGeometry

variable (R : CofiniteSurfaceGroup) {g n : ℕ} (P : PeripheralSystem R.val n)
  (l : SL2Lift (Deck R.val))
  [lDiscrete : DiscreteTopology l.group] [lFree : IsCancelSMul l.group ℍ]

local notation "Γ" => R.val
local notation "Δ" => l.group
local notation "r" => pantsDimension g n
local notation "hf" => actual_reference_native_finite_area R l
local notation "β" => peripheralCuspClassEquiv Γ l P

/-- The same actual cut descriptor depends only on the original reference
surface, its exact named cusps and its ordered simple axes. -/
def referenceNativePantsDescriptor (a : Fin r → PSLAxis Γ) (ha : IsSimpleCut Γ a) :
    MulticurveCutData n r :=
  let κ := prescribedNativeTuple Γ l a
  let hκ := prescribedNativeTuple_simple_disjoint Γ l a ha
  cutData Δ κ hκ.1 hκ.2.1 hκ.2.2 hf β

local notation "D[" a "," ha "]" => referenceNativePantsDescriptor R (g := g) P l a ha

include l lDiscrete lFree in
/-- A single actual reference trinion suffices for the finite reference
pants catalogue, with no measured source involved. -/
theorem exists_finite_original_reference_pants_catalogue_with_trinion
    (base : ReferencePants R P g) (M : GeometricMarkingGroup P)
    {R₃ : CofiniteSurfaceGroup} {P₃ : PeripheralSystem R₃.val 3}
    (trinion : ReferencePants R₃ P₃ 0) :
    ∃ (J : Type) (_ : Finite J) (D' : J → ReferencePants R P g),
      ∀ (a : Fin r → PSLAxis Γ) (_ha : IsSimpleCut Γ a),
        ∃ (j : J) (k : MappingClass P M), ∀ i,
          k • referenceWordClass ((D' j).axis i).deck = referenceWordClass (a i).deck := by
  classical
  let Realized (e : LabelledPantsDiagram n r) :=
    ∃ (a : Fin r → PSLAxis Γ) (ha : IsSimpleCut Γ a), Nonempty (D[a,ha].Isomorphism e.cut)
  let J := {e : LabelledPantsDiagram n r // Realized e}
  let a (j : J) := Classical.choose j.property
  let ha (j : J) := Classical.choose (Classical.choose_spec j.property)
  let e (j : J) : D[a j,ha j].Isomorphism j.val.cut :=
    (Classical.choose_spec (Classical.choose_spec j.property)).some
  have hP (j : J) := exists_original_reference_pants_of_trivalent_cut
    R l P hf (a j) (ha j) base (original_native_maximal_fine_cut_is_pants
      R base.stable P base l (a j) (ha j))
  let D' (j : J) := Classical.choose (hP j)
  refine ⟨J,inferInstance,D',?_⟩
  intro b hb
  have hPants := original_native_maximal_fine_cut_is_pants
    R base.stable P base l b hb
  obtain ⟨code,⟨q⟩⟩ := exists_labelled_pants_diagram D[b,hb] hPants
  let j : J := ⟨code,b,hb,⟨q⟩⟩
  have hFrom (c : Fin (D[a j,ha j]).components) :
      ∃ (Q : CofiniteSurfaceGroup) (P₀ : PeripheralSystem Q.val ((D[a j,ha j]).boundaryCount c)),
        Nonempty (ReferencePants Q P₀ ((D[a j,ha j]).genus c)) := by
    obtain ⟨hG,hN⟩ := original_native_maximal_fine_cut_is_pants R base.stable P base l (a j) (ha j) c
    change (D[a j,ha j]).genus c = 0 at hG
    change (D[a j,ha j]).boundaryCount c = 3 at hN
    rw [hG,hN]
    exact ⟨R₃,P₃,⟨trinion⟩⟩
  obtain ⟨k,hk⟩ := original_reference_tuples_same_orbit_of_native_cut_isomorphism_with_reference_pants
    R P l (a j) b (ha j) hb M ((e j).trans q.symm) hFrom
  refine ⟨j,k,?_⟩
  simpa only [D',Classical.choose_spec (hP j)] using hk

end ReferenceGeometry

universe u v w

variable {P₀ : PsiTheory} {G₀ : WeilPeterssonGeometry.{u, v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u, v, w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}
  (W₀ : ClassicalWPSource B) {g n : ℕ} {hg : WP.Stable g n}
  (S : ClassicalWPTypeSource B g n hg)
  (l : SL2Lift (Deck S.reference.val))
  [lDiscrete : DiscreteTopology l.group] [lFree : IsCancelSMul l.group ℍ]

local notation "Γ" => S.reference.val
local notation "Δ" => l.group
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup
local notation "r" => pantsDimension g n
local notation "hf" => actual_reference_native_finite_area S.reference l
local notation "β" => peripheralCuspClassEquiv Γ l P

/-- The literal descriptor of a full ordered simple tuple on the original
reference surface, retaining each given original cusp label. -/
def originalReferencePantsDescriptor
    (a : Fin r → PSLAxis Γ) (ha : IsSimpleCut Γ a) : MulticurveCutData n r :=
  let κ := prescribedNativeTuple Γ l a
  let hκ := prescribedNativeTuple_simple_disjoint Γ l a ha
  cutData Δ κ hκ.1 hκ.2.1 hκ.2.2 hf β

local notation "D[" a "," ha "]" => originalReferencePantsDescriptor S l a ha

include W₀ l lDiscrete lFree in
/-- Only the realized trivalent diagrams are indexed. The selected reference
systems use the original cofinite surface and its original marking group. -/
theorem exists_finite_original_reference_pants_catalogue :
    ∃ (J : Type) (_ : Finite J) (D' : J → ReferencePants S.reference P g),
      ∀ (a : Fin r → PSLAxis Γ) (_ha : IsSimpleCut Γ a),
        ∃ (j : J) (k : MappingClass P M), ∀ i,
          k • referenceWordClass ((D' j).axis i).deck = referenceWordClass (a i).deck :=
  exists_finite_original_reference_pants_catalogue_with_trinion S.reference P l S.pants M
    (W₀.typeData 0 3 (by decide)).pants

end WP.V5.GenuineChildCut
