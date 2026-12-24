import Papers.WP.Proof.Local.BorderedSource.FixedCapOrbitNative
import Papers.WP.Proof.Local.BorderedSource.FixedCapPhysicalOrbit
import Papers.WP.Proof.Local.BorderedSource.ReferenceOrbitCount

/-! Pointwise equality between the actual rooted native cap catalogue and
the independently defined single reference-word orbit, including multiplicity. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource (GeometricMarkingGroup)
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Spectral (carrierBoundaryLengths)

universe u v

variable {R : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem R.val (k+1)}
  {L : Fin 1 → ℝ} (hL : ∀ i, 0 < L i)
  (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))

local notation "Γ" => BorderedWP.markedImage ρ
local notation "e" => markedReferenceDeckEquiv ρ
local notation "J" => Fin.natAdd k (0 : Fin 1)
local notation "cuff" => e (P.generator J)
local notation "cut(" a ")" => (fun _ : Fin 1 => a)

def FixedCapAxisSplit (b : PSLAxis Γ) (S : Finset (Fin k)) : Prop :=
  IsSimpleCut Γ cut(b) ∧
  ∃ (c : Vertex Γ cut(b)) (r : CutPoint Γ cut(b)),
    r.val ∈ axisSet (cuff : PSL2) ∧
    downstairsComponent Γ cut(b) (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut(b) c ∧
    ∀ j : Fin k, j ∈ S ↔
      downstairsComponent Γ cut(b) (cuspVertex Γ cut(b) (markedCuspPeripherals hL ρ) j) =
        downstairsComponent Γ cut(b) c

/-- The native selector for a single exact allocation of labelled zero ends,
with the actual inherited positive cuff on its other component. -/
def NativeFixedCapCurve {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface Γ)
    (S : Finset (Fin k)) :=
  {γ : B.curves.Primitive // SimpleTrace B γ ∧ B.curves.trace γ ⊆ intrinsicInterior B ∧
    FixedCapAxisSplit hL ρ (C.markedAxisEquiv.symm (B.curves.representative γ)) S}

private theorem referenceWord_eq_iff (a b : Deck R.val) :
    referenceUnorientedWord a = referenceUnorientedWord b ↔ pslConjugateOrInverse a b :=
  ⟨fun h => pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h),Quot.sound⟩

variable (l₀ : SL2Lift (Deck R.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
local notation "T" =>
  {p : FilledPoint l₀.group // p ≠ newPoint l₀.group
    (peripheralCuspClassEquiv R.val l₀ P (Fin.last k))}

/-- On the same native cap, the exact labelled curve catalogue is equivalent
to the one fixed marking orbit on the original deck; the equivalence
preserves physical lengths and assigns multiplicity one to each word. -/
theorem actual_fixed_cap_native_curve_equiv_reference_orbit
    (E : T ≃ₜ ℂ) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M : GeometricMarkingGroup P) (Act : BorderedWP.InversePrecompositionAction P (carrierBoundaryLengths k L) M)
    {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface Γ)
    {m : ℕ} (D : BoundarySystem Γ m)
    (hBoundary : ∀ i, pslConjugateOrInverse cuff (D.axis i).deck)
    (a : PSLAxis R.val) (S : Finset (Fin k))
    (hFixed : ∀ (σ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))
      (_l' : SL2Lift (Deck (BorderedWP.markedImage σ)))
      [DiscreteTopology _l'.group] [IsCancelSMul _l'.group ℍ],
      ∃ b : PSLAxis (BorderedWP.markedImage σ),
        b.deck = markedReferenceDeckEquiv σ a.deck ∧ FixedCapAxisSplit hL σ b S) :
    ∃ f : NativeFixedCapCurve hL ρ C S ≃ ReferenceWordOrbit M a.deck,
      ∀ γ, (f γ).val = referenceUnorientedWord (primitiveReferenceWord ρ C γ.val) ∧
        referenceWordLength ρ (f γ).val = B.curves.length γ.val := by
  classical
  have hJ : (J : Fin (k+1)) = Fin.last k := by apply Fin.ext; simp
  have hLen : 0 < carrierBoundaryLengths k L J := by
    simpa only [carrierBoundaryLengths,Fin.append_right] using hL 0
  have hWalls : ∀ i, pslConjugateOrInverse (e (P.generator (Fin.last k))) (D.axis i).deck := by
    intro i
    rw [←hJ]
    exact hBoundary i
  obtain ⟨g,hg,hS,c,r,hr,hSep,hSplit⟩ := hFixed ρ l
  have hAvoidG : axisSet (cuff : PSL2) ⊆ cutOpen Γ cut(g) :=
    marked_reference_cut_avoids_positive_cuff ρ a g hg J hLen
  have hToWord (γ : NativeFixedCapCurve hL ρ C S) :
      ∃ d : M.geometricAut, pslConjugateOrInverse (d.val a.deck) (primitiveReferenceWord ρ C γ.val) := by
    obtain ⟨_,hInt,hSimple,c',r',hr',hSep',hSplit'⟩ := γ.property
    let b := C.markedAxisEquiv.symm (B.curves.representative γ.val)
    have hAvoidB : axisSet (cuff : PSL2) ⊆ cutOpen Γ cut(b) :=
      (ρ.property.boundary_frontier _ hLen).trans (marked_frontier_in_singletonCutOpen C γ.val hInt)
    have hG : axisSet (e (P.generator (Fin.last k)) : PSL2) ⊆ cutOpen Γ cut(g) := hJ ▸ hAvoidG
    have hB : axisSet (e (P.generator (Fin.last k)) : PSL2) ⊆ cutOpen Γ cut(b) := hJ ▸ hAvoidB
    have hR : r.val ∈ axisSet (e (P.generator (Fin.last k)) : PSL2) := hJ ▸ hr
    have hR' : r'.val ∈ axisSet (e (P.generator (Fin.last k)) : PSL2) := hJ ▸ hr'
    obtain ⟨d,hd⟩ := actual_marked_cut_word_orbit_of_eq_opposite_cusp_partition P l₀ ρ hL M E
      g b (hS.1 0) (hSimple.1 0) hG hB r hR r' hR' c c' (Ne.symm hSep) (Ne.symm hSep')
      (fun j => (hSplit j).symm.trans (hSplit' j))
    exact ⟨d,by simpa only [hg,MulEquiv.symm_apply_apply,primitiveReferenceWord] using hd⟩
  let f (γ : NativeFixedCapCurve hL ρ C S) : ReferenceWordOrbit M a.deck :=
    ⟨referenceUnorientedWord (primitiveReferenceWord ρ C γ.val),by
      obtain ⟨d,hd⟩ := hToWord γ
      exact ⟨d,Quot.sound hd⟩⟩
  have hf : Bijective f := by
    constructor
    · intro γ η he
      apply Subtype.ext
      have hWord := congrArg Subtype.val he
      apply (primitiveReferenceWord_class_eq_iff ρ C γ.val η.val).mpr
      exact (referenceWord_eq_iff _ _).mp hWord
    · intro w
      obtain ⟨d,hd⟩ := w.property
      obtain ⟨γ,hs,hInt,hWord⟩ :=
        native_curve_of_fixed_cap_reference_orbit_word hL ρ l M Act C D hWalls a
          (fun σ l' _ _ => by
            obtain ⟨b,hb,hSimple,_⟩ := hFixed σ l'
            exact ⟨b,hb,hSimple⟩) d
      obtain ⟨_,_,_,_,_,hRooted⟩ :=
        reference_marking_orbit_lifts_actual_rooted_cut hL ρ l M Act C γ hs hInt a S hFixed d hWord
      let w' : NativeFixedCapCurve hL ρ C S := ⟨γ,hs,hInt,hRooted⟩
      exact ⟨w',Subtype.ext ((Quot.sound hWord).symm.trans hd)⟩
  exact ⟨Equiv.ofBijective f hf,fun γ => ⟨rfl,(primitiveReferenceWord_length ρ C γ.val).2.symm⟩⟩

/-- All nonnegative length weights agree pointwise with the exact native
curve sum on this cap. The equivalence uses the actual word of each curve. -/
theorem reference_cap_test_eq_native_curve_sum (M : GeometricMarkingGroup P)
    {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface Γ)
    (b : Deck R.val) (S : Finset (Fin k))
    (f : NativeFixedCapCurve hL ρ C S ≃ ReferenceWordOrbit M b)
    (hf : ∀ γ, referenceWordLength ρ (f γ).val = B.curves.length γ.val)
    (F : ℝ → ℝ≥0∞) :
    referenceOrbitLengthTest M b F (BorderedWP.toModuli ρ) =
      ∑' γ : NativeFixedCapCurve hL ρ C S, F (B.curves.length γ.val) := by
  rw [referenceOrbitLengthTest_toModuli]
  symm
  calc
    _ = ∑' γ : NativeFixedCapCurve hL ρ C S, F (referenceWordLength ρ (f γ).val) :=
      tsum_congr fun γ => congrArg F (hf γ).symm
    _ = _ := f.tsum_eq (fun w : ReferenceWordOrbit M b => F (referenceWordLength ρ w.val))

/-- The original finite length catalogue gives finite orbit windows through
the exact physical word equivalence. -/
theorem reference_cap_lt_window_finite (M : GeometricMarkingGroup P)
    {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface Γ)
    (b : Deck R.val) (S : Finset (Fin k))
    (f : NativeFixedCapCurve hL ρ C S ≃ ReferenceWordOrbit M b)
    (hf : ∀ γ, referenceWordLength ρ (f γ).val = B.curves.length γ.val) (c : ℝ) :
    Set.Finite {w : ReferenceWordOrbit M b | referenceWordLength ρ w.val < c} := by
  apply Set.Finite.of_injOn (f:=fun w => (f.symm w).val)
    (t:=(B.curves.short c : Set B.curves.Primitive))
  · intro w hw
    apply (B.curves.mem_short c (f.symm w).val).mpr
    have h := hf (f.symm w)
    rw [f.apply_symm_apply] at h
    change B.curves.length (f.symm w).val ≤ c
    rw [←h]
    exact (show referenceWordLength ρ w.val < c from hw).le
  · intro x _ y _ he
    exact f.symm.injective (Subtype.ext he)
  · exact (B.curves.short c).finite_toSet

/-- The closed cutoff test is the original finite weighted sum, using the
same primitive period and one contribution from each selected curve. -/
theorem reference_cap_closed_cutoff_eq_native_finset_sum (M : GeometricMarkingGroup P)
    {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface Γ)
    (b : Deck R.val) (S : Finset (Fin k))
    (f : NativeFixedCapCurve hL ρ C S ≃ ReferenceWordOrbit M b)
    (hf : ∀ γ, referenceWordLength ρ (f γ).val = B.curves.length γ.val)
    (F : ℝ → ℝ≥0∞) (d : ℝ) :
    referenceOrbitLengthTest M b (fun t => if t ≤ d then F t else 0) (BorderedWP.toModuli ρ) =
      ∑ γ ∈ B.curves.short d, if SimpleTrace B γ ∧ B.curves.trace γ ⊆ intrinsicInterior B ∧
        FixedCapAxisSplit hL ρ (C.markedAxisEquiv.symm (B.curves.representative γ)) S
        then F (B.curves.length γ) else 0 := by
  classical
  let U : Set B.curves.Primitive :=
    {γ | SimpleTrace B γ ∧ B.curves.trace γ ⊆ intrinsicInterior B ∧
      FixedCapAxisSplit hL ρ (C.markedAxisEquiv.symm (B.curves.representative γ)) S}
  let test (γ : B.curves.Primitive) : ℝ≥0∞ :=
    if B.curves.length γ ≤ d then F (B.curves.length γ) else 0
  have hSum := reference_cap_test_eq_native_curve_sum hL ρ M C b S f hf
    (fun t => if t ≤ d then F t else 0)
  change _ = ∑ γ ∈ B.curves.short d, if γ ∈ U then F (B.curves.length γ) else 0
  rw [hSum]
  change (∑' γ : U, test γ.val) = _
  rw [tsum_subtype]
  calc
    (∑' γ, U.indicator test γ) = ∑ γ ∈ B.curves.short d, U.indicator test γ := by
      apply tsum_eq_sum
      intro γ hγ
      have hN : ¬ B.curves.length γ ≤ d := fun h => hγ ((B.curves.mem_short d γ).mpr h)
      simp [Set.indicator_apply,test,hN]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro γ hγ
      have h : B.curves.length γ ≤ d := (B.curves.mem_short d γ).mp hγ
      simp only [Set.indicator_apply,test,ite_eq_left h]

end WP.V5.Local.BorderedSource
