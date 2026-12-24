import Papers.WP.Proof.Tight.JointTightWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes

/-! A single geometric marking identifies all primitive geodesics,
preserving length and simplicity. No bound on length or restriction
to a simple or disjoint window enters the correspondence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightClasses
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
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open WP.V5.Local.WordMinimum
open Protected WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

open TightWords

variable (q : MarkedClass P (fun _ => 0)) (Λ : SurfaceGroup)
  (l : SL2Lift (Deck Λ)) [IsCancelSMul l.group ℍ]
  (f : Deck R.val ≃* Deck Λ)
  (hp : ∀ b : Deck R.val,
    TightWords.length q (referenceUnorientedWord b) = physicalLength (f b : PSL2))

abbrev Catalogue := {a : Curves q // Primitive a.val}

def label (c : Classes.Primitive l.group) : ReferenceUnorientedWord R :=
  referenceUnorientedWord (f.symm (nativeReferencePSLAxis Λ l c).deck)

theorem label_injective : Injective (label Λ l f) := by
  intro c d he
  have hh := pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact he)
  have hv := pslConjugateOrInverse_map f hh
  apply native_reference_word_injective Λ l
  apply (referenceWordClass_eq_iff _ _).mpr
  simpa only [MulEquiv.apply_symm_apply] using hv

theorem label_primitive (c : Classes.Primitive l.group) : Primitive (label Λ l f c) := by
  let a := nativeReferencePSLAxis Λ l c
  refine ⟨f.symm a.deck, rfl, ?_, ?_⟩
  · intro he
    have hb := congrArg f he
    rw [f.apply_symm_apply, map_one] at hb
    exact a.primitive 1 2 le_rfl (by rw [one_pow, hb])
  intro d m hm he
  apply a.primitive (f d) m hm
  simpa only [map_pow, MulEquiv.apply_symm_apply] using congrArg f he

include hp in
theorem label_length (c : Classes.Primitive l.group) :
    TightWords.length q (label Λ l f c) = Classes.length l.group c := by
  unfold label
  rw [hp, f.apply_symm_apply]
  let a := nativeReferencePSLAxis Λ l c
  exact pslWaistLength_eq_period _ a.axis a.isometry _ a.period_pos a.translates

include hp in
theorem enumerate :
    ∃ e : Classes.Primitive l.group ≃ Catalogue q, ∀ c, (e c).val.val = label Λ l f c := by
  have hpos (c) : 0 < TightWords.length q (label Λ l f c) :=
    (nativeReferencePSLAxis Λ l c).period_pos.trans_eq (label_length q Λ l f hp c).symm
  let u : Classes.Primitive l.group → Catalogue q :=
    fun c => ⟨⟨label Λ l f c, hpos c⟩, label_primitive Λ l f c⟩
  have hi : Injective u := fun _ _ he =>
    label_injective Λ l f (congrArg (fun w : Catalogue q => w.val.val) he)
  have hs : Surjective u := by
    intro c
    obtain ⟨d, hd, hd'⟩ := c.property
    have h : 0 < physicalLength (f d : PSL2) := by
      rw [← hp, hd]
      exact c.val.property
    have hn : (f d : PSL2) ≠ 1 := by
      intro he
      rw [he] at h
      exact h.ne' (by simp [physicalLength])
    have ha : IsAxial (f d : PSL2) := by
      by_contra hf
      exact h.ne' (original_physicalLength_of_parabolic
        ((parabolic_iff_not_axial_of_deck Λ _ (f d).property hn).mpr hf))
    obtain ⟨g, hg, p, hpos, ht⟩ := ha
    have hprim (b) (m : ℕ) (hm : 2 ≤ m) (he : b ^ m = f d) : False := by
      apply hd'.2 (f.symm b) m hm
      simpa only [map_pow, MulEquiv.symm_apply_apply] using congrArg f.symm he
    let a : PSLAxis Λ := ⟨f d, g, hg, p, hpos, ht, hprim⟩
    let v := Classes.classOf l.group (nativePrimitiveAxis Λ l a)
    refine ⟨v, Subtype.ext (Subtype.ext ?_)⟩
    change label Λ l f v = c.val.val
    have hh := (referenceWordClass_eq_iff _ _).mp (original_referenceWordClass_native_axis Λ l a)
    have he := pslConjugateOrInverse_map f.symm hh
    change pslConjugateOrInverse _ (f.symm (f d)) at he
    rw [f.symm_apply_apply] at he
    exact (Quot.sound he).trans hd
  exact ⟨Equiv.ofBijective u ⟨hi, hs⟩, fun _ => rfl⟩

def NativeSimple (c : Classes.Primitive l.group) : Prop :=
  InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c))

variable [DiscreteTopology l.group] (F : ℍ ≃ₜ ℍ)
  (hF : ∀ (d : Deck R.val) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
  (hAx : ∀ d : Deck R.val, IsAxial (f d : PSL2) ↔ IsAxial (d : PSL2))

include hp hF hAx in
theorem simple_iff (c : Classes.Primitive l.group) :
    NativeSimple Λ l c ↔ Simple P (label Λ l f c) := by
  let a := nativeReferencePSLAxis Λ l c
  constructor
  · intro hs
    let κ : Fin 1 → Classes.Primitive l.group := fun _ => c
    have hcut := nativeReferencePSLAxes_simple Λ l κ (fun _ => hs)
      (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    have hact (d : Deck Λ) (z : ℍ) :
        F.symm ((d : PSL2) • z) = (f.symm d : PSL2) • F.symm z := by
      apply F.injective
      rw [F.apply_symm_apply, hF, f.apply_symm_apply, F.apply_symm_apply]
    have ha : IsAxial (f.symm a.deck : PSL2) := by
      rw [← hAx, f.apply_symm_apply]
      exact ⟨a.axis, a.isometry, a.period, a.period_pos, a.translates⟩
    obtain ⟨b, hb, hv⟩ := exists_geometrically_transported_simple_axes Λ R.val
      (nativeReferencePSLAxis Λ l ∘ κ) hcut f.symm F.symm hact (fun _ => ha)
    refine ⟨⟨_, Or.inr ⟨b 0, rfl, hv.1 0⟩⟩, ?_⟩
    exact congrArg (referenceUnorientedWord (R := R)) (hb 0)
  rintro ⟨v, hv⟩
  have hi : ¬ ∃ i, boundary P i = v := by
    rintro ⟨i, rfl⟩
    have h := (cycle_length q (boundary P i)).trans (congrArg (TightWords.length q) hv)
    rw [boundary_length, label_length q Λ l f hp] at h
    exact a.period_pos.ne h
  obtain ⟨b, hb⟩ := CuspAxisTest.represent v hi
  let u := CuspGuard.singleton b.val
  have hax (i) : IsAxial (f (u i).deck : PSL2) :=
    (hAx _).mpr ⟨(u i).axis, (u i).isometry, (u i).period, (u i).period_pos, (u i).translates⟩
  obtain ⟨d, hd, ht⟩ := exists_geometrically_transported_simple_axes R.val Λ u
    (CuspGuard.simple b) f F hF hax
  have he : referenceUnorientedWord (u 0).deck = label Λ l f c :=
    (congrArg Subtype.val hb).trans hv
  have hh := pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact he)
  have hq := pslConjugateOrInverse_map f hh
  change pslConjugateOrInverse (f (u 0).deck) (f (f.symm a.deck)) at hq
  rw [← hd, f.apply_symm_apply] at hq
  have hev : prescribedNativeTuple Λ l d 0 = c := by
    have hclass := (native_primitive_class_eq_iff_referenceWordClass Λ l (d 0) a).mpr
      ((referenceWordClass_eq_iff _ _).mpr hq)
    exact hclass.trans (congrFun (prescribedNativeTuple_nativeReferencePSLAxis Λ l
      (fun _ : Fin 1 => c)) 0)
  rw [← hev]
  exact (prescribedNativeTuple_simple_disjoint Λ l d ht).2.1 0

end WP.V5.GenuineChildCut.TightClasses
end
