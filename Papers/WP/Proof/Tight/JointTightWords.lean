import Papers.WP.Proof.Tight.JointTightFinite
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMixedPeripheralLength
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualMarkedPrimitiveClass
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInvariance
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.GeodesicBoundary
import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.Spectrum
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.LiftedCoreArea
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! The full marked geodesic catalogue on a mixed WP surface, including
boundary geodesics and nonprimitive words. Only positive translation length
is needed for the carrier. On cusped surfaces it is a fixed set of labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightWords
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

def length (q : MarkedClass P L) (w : ReferenceUnorientedWord R) : ℝ :=
  let d := (Quot.exists_rep w).choose
  referenceCutLength d (markedToReferenceCutCover d q)

theorem physical (ρ : MarkedRepresentation P L) (b : Deck R.val) :
    length (toMarkedClass ρ) (referenceUnorientedWord b) = physicalLength (ρ.val.hom b) := by
  let d := (Quot.exists_rep (referenceUnorientedWord b)).choose
  have hd : referenceUnorientedWord d = referenceUnorientedWord b :=
    (Quot.exists_rep (referenceUnorientedWord b)).choose_spec
  change referenceWordLength ρ (referenceUnorientedWord d) = _
  rw [hd, referenceWordLength_mk]

theorem measurable_length (w : ReferenceUnorientedWord R) :
    Measurable (fun q : MarkedClass P L => length q w) := by
  let d := (Quot.exists_rep w).choose
  exact (referenceCutLength_measurable d).comp
    (isQuotientMap_markedToReferenceCutCover d).continuous.measurable

theorem cycle_length (q : MarkedClass P L) (c : Cycle P) :
    cycleLength q c = length q c.val := by
  by_cases h : ∃ i, boundary P i = c
  · obtain ⟨i, rfl⟩ := h
    rw [boundary_length]
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep q
    exact ((physical ρ (P.generator i)).trans (original_mixed_peripheral_physicalLength ρ i)).symm
  rw [cycleLength, dite_eq_right h]
  rfl

theorem positive_axial (ρ : MarkedRepresentation P L) (b : Deck R.val) :
    0 < physicalLength (ρ.val.hom b) ↔ IsAxial (ρ.val.hom b) := by
  constructor
  · intro h
    have hn : ρ.val.hom b ≠ 1 := by
      intro he
      rw [he] at h
      have he' : physicalLength 1 = 0 := by simp [physicalLength]
      exact h.ne' he'
    by_contra ha
    exact h.ne' (original_physicalLength_of_parabolic
      ((parabolic_iff_not_axial_of_deck (BorderedWP.markedImage ρ) _ ⟨b, rfl⟩ hn).mpr ha))
  · rintro ⟨f, hf, t, ht, ha⟩
    exact ht.trans_eq (pslWaistLength_eq_period _ f hf t ht ha).symm

def Axial (w : ReferenceUnorientedWord R) : Prop :=
  ∃ b : Deck R.val, referenceUnorientedWord b = w ∧ IsAxial (b : PSL2)

theorem cusp (q : MarkedClass P (fun _ => 0)) (w : ReferenceUnorientedWord R) :
    0 < length q w ↔ Axial w := by
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have he : toMarkedClass ρ = q := hρ
  rw [← he]
  let τ : FN.MarkedRepresentation P :=
    ⟨ρ.val, ((actualZeroSliceIdentification P).admissible_iff ρ.val).mp ρ.property⟩
  constructor
  · obtain ⟨b, hb⟩ := Quot.exists_rep w
    have hw : referenceUnorientedWord b = w := hb
    rw [← hw, physical, positive_axial]
    exact fun h => ⟨b, rfl, (actual_marked_image_axial_iff τ b).mp h⟩
  · rintro ⟨b, rfl, h⟩
    rw [physical, positive_axial]
    exact (actual_marked_image_axial_iff τ b).mpr h

def Primitive (w : ReferenceUnorientedWord R) : Prop :=
  ∃ d : Deck R.val, referenceUnorientedWord d = w ∧ IsPrimitiveDeck R.val d

def Simple (P : PeripheralSystem R.val n) (w : ReferenceUnorientedWord R) : Prop :=
  ∃ c : Cycle P, c.val = w

theorem simple_primitive {w : ReferenceUnorientedWord R} (hs : Simple P w) : Primitive w := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := hs
  rcases hu with ⟨i, rfl⟩ | ⟨a, rfl, _⟩
  · exact ⟨_, rfl, P.primitive i⟩
  exact ⟨a.deck, rfl, fun h => a.primitive 1 2 le_rfl (by rw [one_pow, h]), a.primitive⟩

/-- All translates of the reference axes, including the axes of powers. -/
def trace (w : ReferenceUnorientedWord R) : Set ℍ :=
  {z | ∃ d : Deck R.val, referenceUnorientedWord d = w ∧ z ∈ axisSet (d : PSL2)}

/-- The reference cusp of a word on a labelled boundary component. -/
def atBoundary (P : PeripheralSystem R.val n) (w : ReferenceUnorientedWord R) (i : Fin n) :=
  ∃ m : ℤ, m ≠ 0 ∧ referenceUnorientedWord (P.generator i ^ m) = w

def Apart (P : PeripheralSystem R.val n) (a b : ReferenceUnorientedWord R) : Prop :=
  Disjoint (trace a) (trace b) ∧ Disjoint (atBoundary P a : Set (Fin n)) (atBoundary P b)

abbrev Curves (q : MarkedClass P L) := {w : ReferenceUnorientedWord R // 0 < length q w}

def deckEquiv (ρ : MarkedRepresentation P L) : Deck R.val ≃* Deck (BorderedWP.markedImage ρ) :=
  MulEquiv.ofBijective ρ.val.hom.rangeRestrict
    ⟨fun _ _ h => ρ.property.faithful (congrArg Subtype.val h), ρ.val.hom.rangeRestrict_surjective⟩

theorem axis (ρ : MarkedRepresentation P L) (w : ReferenceUnorientedWord R)
    (h : 0 < length (toMarkedClass ρ) w) (hp : Primitive w) :
    ∃ a : PSLAxis (BorderedWP.markedImage ρ),
      referenceUnorientedWord ((deckEquiv ρ).symm a.deck) = w ∧
      a.period = length (toMarkedClass ρ) w := by
  obtain ⟨b, rfl, hb⟩ := hp
  rw [physical] at h ⊢
  let e := deckEquiv ρ
  obtain ⟨f, hf, t, ht, ha⟩ := (positive_axial ρ b).mp h
  have hprim (d) (m : ℕ) (hm : 2 ≤ m) (he : d ^ m = e b) : False := by
    apply hb.2 (e.symm d) m hm
    simpa only [map_pow, e.symm_apply_apply] using congrArg e.symm he
  refine ⟨⟨e b, f, hf, t, ht, ha, hprim⟩, ?_, ?_⟩
  · exact congrArg (referenceUnorientedWord (R := R)) (e.symm_apply_apply b)
  exact (pslWaistLength_eq_period _ f hf t ht ha).symm

/- Every primitive bounded window embeds in the actual convex-core catalogue. -/
set_option maxHeartbeats 1200000 in
-- The finite catalogue and the transported primitive classes use the identical lift.
theorem finite (q : MarkedClass P L) (b : ℝ) :
    Set.Finite {c : {a : Curves q // Primitive a.val} | length q c.val.val ≤ b} := by
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have hq : toMarkedClass ρ = q := hρ
  subst q
  let Γ := BorderedWP.markedImage ρ
  let l := surfaceLift Γ
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let C := CoreCover.coreDomain (Deck Γ)
  have hInt : (interior C).Nonempty := ρ.property.core_interior_nonempty
  have hGeo := CoreCover.coreDomain_locallyGeodesicBoundary_of_nonempty_interior (Deck Γ) hInt
  have hArea : OrbitSurface.area l.group (imageDomain l.group C) ≠ ⊤ :=
    (FiniteCutPantsModel.lifted_core_area_eq Γ l).symm.trans_ne ρ.property.core_finite
  obtain ⟨o, ho⟩ := hInt
  let short := CoreCatalogue.shortClasses l.group C (FGCore.core_invariant (Deck Γ) l)
    (CoreCover.coreDomain_closed (Deck Γ)) (CoreCover.coreDomain_convex (Deck Γ)) hGeo o ho hArea b
  have hShort (u : Classes.Primitive l.group) : u ∈ short ↔ Classes.length l.group u ≤ b :=
    CoreCatalogue.mem_shortClasses l.group C (FGCore.core_invariant (Deck Γ) l)
      (CoreCover.coreDomain_closed (Deck Γ)) (CoreCover.coreDomain_convex (Deck Γ))
        hGeo o ho hArea b u
  let S := {c : {a : Curves (toMarkedClass ρ) // Primitive a.val} |
    length (toMarkedClass ρ) c.val.val ≤ b}
  choose a ha ht using fun c : S => axis ρ c.val.val.val c.val.val.property c.val.property
  let u (c : S) : Classes.Primitive l.group :=
    Classes.classOf l.group (nativePrimitiveAxis Γ l (a c))
  have hl (c : S) : u c ∈ short :=
    (hShort (u c)).mpr ((Classes.period_class l.group (nativePrimitiveAxis Γ l (a c))).trans_le
      ((ht c).trans_le c.property))
  let v : S → ↥short := fun c => ⟨u c, hl c⟩
  apply Finite.of_injective v
  intro c d he
  have he' : u c = u d := congrArg Subtype.val he
  have hh := (native_primitive_class_eq_iff_referenceWordClass Γ l _ _).mp he'
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rw [← ha, ← ha]
  exact Quot.sound (pslConjugateOrInverse_map (deckEquiv ρ).symm
    ((referenceWordClass_eq_iff _ _).mp hh))

end WP.V5.GenuineChildCut.TightWords
end
