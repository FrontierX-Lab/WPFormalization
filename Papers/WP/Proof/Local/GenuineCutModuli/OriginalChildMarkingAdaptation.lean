import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceTupleOrbitCompleteness
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberCoreMarkingRelabel

/-! Change a fixed child marking by the original label-preserving
mapping class that carries its standard FN cuffs to the inherited cuffs. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CuspLabels WP.V5.Local.CoreMarking WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.V5.Local.WordMinimum
open WP.V5.Local.BorderedSource (pslConjugateOrInverse_map)
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.V5.ReindexedCut WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel FiniteCut.MarkedCut

private theorem exists_original_core_marking_precompose
    {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n : ℕ}
    {P : PeripheralSystem R.val n} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
    (e : Fin (a+k) ≃ Fin n) (M : CoreMarking R Γ (reindexPeripheral P e) Q B)
    (f : MulAut (Deck R.val)) (hf : GeometricMarkingChange P f) :
    ∃ M' : CoreMarking R Γ (reindexPeripheral P e) Q B, M'.equivalence = f.trans M.equivalence := by
  obtain ⟨hLabel,F,hF,hAct⟩ := hf
  refine ⟨{
    equivalence := f.trans M.equivalence
    plane := F.trans M.plane
    oriented := opening_isotopy_trans hF M.oriented
    equivariant := fun d z => by
      change M.plane (F ((d : PSL2) • z)) = (M.equivalence (f d) : PSL2) • M.plane (F z)
      rw [hAct,M.equivariant]
    cusp_labels := fun i => ?_
    boundary_labels := fun i => ?_ },rfl⟩
  · obtain ⟨d,hd⟩ := hLabel (e (Fin.castAdd k i))
    have hWord : pslConjugateOrInverse ((reindexPeripheral P e).generator (Fin.castAdd k i))
        (f ((reindexPeripheral P e).generator (Fin.castAdd k i))) := ⟨d,Or.inl hd⟩
    exact pslConjugate_trans (pslConjugate_symm (pslConjugateOrInverse_map M.equivalence hWord)) (M.cusp_labels i)
  · obtain ⟨d,hd⟩ := hLabel (e (Fin.natAdd a i))
    have hWord : pslConjugateOrInverse ((reindexPeripheral P e).generator (Fin.natAdd a i))
        (f ((reindexPeripheral P e).generator (Fin.natAdd a i))) := ⟨d,Or.inl hd⟩
    exact pslConjugate_trans (pslConjugate_symm (pslConjugateOrInverse_map M.equivalence hWord)) (M.boundary_labels i)

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {g n r : ℕ} {st : Stable g n}
  (W : ClassicalWPSource SB) (S : ClassicalWPTypeSource SB g n st)
  (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (a b : Fin r → PSLAxis S.reference.val) (ha : IsSimpleCut S.reference.val a) (hb : IsSimpleCut S.reference.val b)

local notation "R" => S.reference
local notation "P" => S.referencePeripheral
local notation "α" => prescribedNativeTuple (R).val l a
local notation "β" => prescribedNativeTuple (R).val l b
local notation "hα" => prescribedNativeTuple_simple_disjoint (R).val l a ha
local notation "hβ" => prescribedNativeTuple_simple_disjoint (R).val l b hb
local notation "hf" => actual_reference_native_finite_area R l
local notation "label" => peripheralCuspClassEquiv (R).val l P

include W in
/-- The actual original child marking can be adapted to its ordered
inherited axes while keeping every original external label. -/
theorem exists_original_child_marking_adapted_to_inherited_axes
    (I : (cutData l.group α (hα).1 (hα).2.1 (hα).2.2 hf label).Isomorphism
      (cutData l.group β (hβ).1 (hβ).2.1 (hβ).2.2 hf label))
    {Γ : SurfaceGroup} {q k : ℕ} {Q : PeripheralSystem Γ q} {B : BoundarySystem Γ k}
    (e : Fin (q+k) ≃ Fin n) (M : CoreMarking R Γ (reindexPeripheral P e) Q B)
    (d : Fin r → PSLAxis Γ) (hPull : ∀ i, (b i).deck = M.equivalence.symm (d i).deck) :
    ∃ M' : CoreMarking R Γ (reindexPeripheral P e) Q B,
      ∀ i, pslConjugateOrInverse (M'.equivalence (a i).deck) (d i).deck := by
  obtain ⟨k,hk⟩ := original_reference_tuples_same_orbit_of_native_cut_isomorphism W S l a b ha hb I
  obtain ⟨f,hf'⟩ := Quot.exists_rep k
  have hf'' : mappingClassOf P S.markingGroup f = k := hf'
  have hGeo := (S.markingGroup.geometric_mem f.val).mp f.property
  obtain ⟨M',hM'⟩ := exists_original_core_marking_precompose e M f.val hGeo
  refine ⟨M',fun i => ?_⟩
  have hi := hk i
  rw [←hf'',markingClassOf_referenceWordClass] at hi
  have hWord : pslConjugateOrInverse (f.val (a i).deck) (b i).deck :=
    (referenceWordClass_eq_iff _ _).mp hi
  have h := pslConjugateOrInverse_map M.equivalence hWord
  rw [hPull i,M.equivalence.apply_symm_apply] at h
  rw [hM']
  exact h

end WP.V5.GenuineChildCut
