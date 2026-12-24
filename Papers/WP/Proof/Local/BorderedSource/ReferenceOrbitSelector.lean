import Papers.WP.Proof.Local.BorderedSource.MarkedPrescribedCut
import Papers.WP.Proof.Local.BorderedSource.ReferenceCutCover
import Papers.WP.Proof.Local.BorderedSource.SingletonCutShoreTransport
import Papers.WP.Proof.Local.FullWindowGroups.ActualWindows

/-! The inverse marking action preserves the physical quotient. A fixed
reference axis representing a primitive in that quotient keeps the actual
zero-end cusp labels and the inherited positive cuff on their same shores. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry (SimpleTrace intrinsicInterior)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.V5.Local.WindowGroup (states_eq_of_groups_eq)
open WP.V5.Local.FullWordCut (axisSet_conjugate)

universe u v

section Marking
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} {M : WPSource.GeometricMarkingGroup P}

theorem markedImage_eq_of_precomposition
    (ρ σ : BorderedWP.MarkedRepresentation P L) (a : M.geometricAut)
    (hσ : ∀ w : Deck R.val, σ.val.hom w = ρ.val.hom (a.val w)) :
    BorderedWP.markedImage σ = BorderedWP.markedImage ρ := by
  apply Subtype.ext
  apply states_eq_of_groups_eq
  change σ.val.hom.range = ρ.val.hom.range
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨a.val w,(hσ w).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨v,hv⟩ := a.val.surjective w
    exact ⟨v,(hσ v).trans (congrArg ρ.val.hom hv)⟩

/-- The same physical deck class of each individual, oriented peripheral
word is preserved by the actual geometric marking change. -/
theorem peripheral_conjugate_of_precomposition
    (ρ σ : BorderedWP.MarkedRepresentation P L) (a : M.geometricAut)
    (hσ : ∀ w : Deck R.val, σ.val.hom w = ρ.val.hom (a.val w))
    (e : Deck (BorderedWP.markedImage σ) ≃* Deck (BorderedWP.markedImage ρ))
    (he : ∀ d : Deck (BorderedWP.markedImage σ), ((e d : Deck _) : PSL2) = (d : PSL2))
    (i : Fin n) :
    ∃ d : Deck (BorderedWP.markedImage ρ),
      e (markedReferenceDeckEquiv σ (P.generator i)) =
        d * markedReferenceDeckEquiv ρ (P.generator i) * d⁻¹ := by
  obtain ⟨w,hw⟩ := ((M.geometric_mem a.val).mp a.property).1 i
  refine ⟨markedReferenceDeckEquiv ρ w,Subtype.ext ?_⟩
  rw [he]
  change σ.val.hom (P.generator i) =
    ρ.val.hom w * ρ.val.hom (P.generator i) * (ρ.val.hom w)⁻¹
  rw [hσ,hw,map_mul,map_mul,map_inv]

end Marking

def sameImageLift {Γ Δ : SurfaceGroup} (h : Γ = Δ) (l : SL2Lift (Deck Γ)) :
    SL2Lift (Deck Δ) where
  group := l.group
  equivalence := l.equivalence.trans (MulEquiv.subgroupCongr (congrArg (fun G : SurfaceGroup => G.val.group) h))
  projects x := l.projects x

def imageDeckEquiv {Γ Δ : SurfaceGroup} (h : Γ = Δ) : Deck Γ ≃* Deck Δ := by
  subst Δ
  exact MulEquiv.refl _

theorem imageDeckEquiv_read {Γ Δ : SurfaceGroup} (h : Γ = Δ) (d : Deck Γ) :
    (imageDeckEquiv h d : PSL2) = (d : PSL2) := by
  subst Δ
  rfl

def imageAxis {Γ Δ : SurfaceGroup} (h : Γ = Δ) (a : PSLAxis Γ) : PSLAxis Δ := by
  subst Δ
  exact a

private def imagePeripherals {Γ Δ : SurfaceGroup} {k : ℕ}
    (h : Γ = Δ) (P : PeripheralSystem Γ k) : PeripheralSystem Δ k := by
  subst Δ
  exact P

theorem imageAxis_deck {Γ Δ : SurfaceGroup} (h : Γ = Δ) (a : PSLAxis Γ) :
    (imageAxis h a).deck = imageDeckEquiv h a.deck := by
  subst Δ
  rfl

private theorem imagePeripherals_generator {Γ Δ : SurfaceGroup} {k : ℕ}
    (h : Γ = Δ) (P : PeripheralSystem Γ k) (i : Fin k) :
    (imagePeripherals h P).generator i = imageDeckEquiv h (P.generator i) := by
  subst Δ
  rfl

private theorem primitive_under_deck_equiv {Γ Δ : SurfaceGroup} (e : Deck Γ ≃* Deck Δ)
    (p : Deck Γ) (hp : IsPrimitiveDeck Γ p) : IsPrimitiveDeck Δ (e p) := by
  refine ⟨fun h => hp.1 (e.injective (h.trans e.map_one.symm)),?_⟩
  intro q m hm hq
  apply hp.2 (e.symm q) m hm
  simpa only [map_pow,MulEquiv.symm_apply_apply] using congrArg e.symm hq

private def rootedLabelSplit {Γ : SurfaceGroup} {k : ℕ}
    (a : PSLAxis Γ) (P : PeripheralSystem Γ k) (p : Deck Γ) (S : Finset (Fin k)) : Prop :=
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  IsSimpleCut Γ cut ∧
  ∃ (c : Vertex Γ cut) (r : CutPoint Γ cut),
    r.val ∈ axisSet (p : PSL2) ∧
    downstairsComponent Γ cut (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut c ∧
    ∀ j : Fin k, j ∈ S ↔
      downstairsComponent Γ cut (cuspVertex Γ cut P j) = downstairsComponent Γ cut c

private theorem image_rootedLabelSplit {Γ Δ : SurfaceGroup} {k : ℕ}
    (h : Γ = Δ) (a : PSLAxis Γ) (P : PeripheralSystem Γ k) (p : Deck Γ)
    (S : Finset (Fin k)) :
    rootedLabelSplit a P p S →
      rootedLabelSplit (imageAxis h a) (imagePeripherals h P) (imageDeckEquiv h p) S := by
  subst Δ
  exact id

variable {R : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem R.val (k+1)}
  {L : Fin 1 → ℝ} (hL : ∀ i, 0 < L i)
  (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))

private theorem actual_rootedLabelSplit_of_same_quotient
    {σ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L)}
    {M : WPSource.GeometricMarkingGroup P} (u : M.geometricAut)
    (hσ : ∀ w : Deck R.val, σ.val.hom w = ρ.val.hom (u.val w))
    (hΓ : BorderedWP.markedImage σ = BorderedWP.markedImage ρ)
    {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (hInt : B.curves.trace γ ⊆ intrinsicInterior B)
    (b : PSLAxis (BorderedWP.markedImage σ)) (S : Finset (Fin k))
    (hSplit : rootedLabelSplit b (markedCuspPeripherals hL σ)
      (markedReferenceDeckEquiv σ (P.generator (Fin.natAdd k (0 : Fin 1)))) S)
    (hb : pslConjugateOrInverse (imageAxis hΓ b).deck
      (C.markedAxisEquiv.symm (B.curves.representative γ)).deck) :
    rootedLabelSplit (C.markedAxisEquiv.symm (B.curves.representative γ))
      (markedCuspPeripherals hL ρ)
      (markedReferenceDeckEquiv ρ (P.generator (Fin.natAdd k (0 : Fin 1)))) S := by
  let Γ := BorderedWP.markedImage ρ
  let e := imageDeckEquiv hΓ
  let j₀ := Fin.natAdd k (0 : Fin 1)
  let p := markedReferenceDeckEquiv ρ (P.generator j₀)
  let q := e (markedReferenceDeckEquiv σ (P.generator j₀))
  let P₀ := markedCuspPeripherals hL ρ
  let Q₀ := imagePeripherals hΓ (markedCuspPeripherals hL σ)
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let b' := imageAxis hΓ b
  let A : Fin 1 → PSLAxis Γ := fun _ => a
  let B' : Fin 1 → PSLAxis Γ := fun _ => b'
  obtain ⟨hsB,c,r,hr,hAway,hLabels⟩ := image_rootedLabelSplit hΓ b _ _ S hSplit
  change IsSimpleCut Γ B' at hsB
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe c
  change ConnectedComponents.mk x = c at hx
  have hTrace := pslAxisTrace_eq_of_conjugateOrInverse b' a hb
  have hOpen : cutOpen Γ A = cutOpen Γ B' := by
    simp only [cutOpen,downstairsCut,A,B',iUnion_const]
    exact congrArg (fun Z : Set (OrbitSurface Γ) => (projection Γ ⁻¹' Z)ᶜ) hTrace
  have hSimple : Set.InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period) := by
    have hPeriod := (C.marked_axis_class_length_trace B.curves a).1
    rw [show B.curves.classOf (C.markedAxisEquiv a) = γ from
      (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
        (B.curves.class_representative γ)] at hPeriod
    have hNative := (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
    rw [hPeriod] at hNative
    intro r hr t ht he
    exact hNative hr ht (Subtype.ext he)
  have hsA : IsSimpleCut Γ A :=
    ⟨fun _ => hSimple,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hCusps (j : Fin k) : ∃ d : Deck Γ, Q₀.generator j = d * P₀.generator j * d⁻¹ := by
    rw [imagePeripherals_generator]
    exact peripheral_conjugate_of_precomposition ρ σ u hσ e (imageDeckEquiv_read hΓ) (Fin.castAdd 1 j)
  have hCuff : ∃ d : Deck Γ, q = d * p * d⁻¹ :=
    peripheral_conjugate_of_precomposition ρ σ u hσ e (imageDeckEquiv_read hΓ) j₀
  have hLen : 0 < carrierBoundaryLengths k L j₀ := by
    simpa only [j₀,carrierBoundaryLengths,Fin.append_right] using hL 0
  have hpAx : IsAxial (p : PSL2) := ρ.property.boundary_axial j₀ hLen
  have hqAx : IsAxial (q : PSL2) := by
    rw [imageDeckEquiv_read]
    exact σ.property.boundary_axial j₀ hLen
  have hpPrim : IsPrimitiveDeck Γ p := primitive_under_deck_equiv (markedReferenceDeckEquiv ρ) _ (P.primitive j₀)
  have hqPrim : IsPrimitiveDeck Γ q := primitive_under_deck_equiv e _
    (primitive_under_deck_equiv (markedReferenceDeckEquiv σ) _ (P.primitive j₀))
  have hAvoidP : axisSet (p : PSL2) ⊆ cutOpen Γ A :=
    (ρ.property.boundary_frontier j₀ hLen).trans (marked_frontier_in_singletonCutOpen C γ hInt)
  have hAvoidQ : axisSet (q : PSL2) ⊆ cutOpen Γ B' := by
    rw [← hOpen]
    obtain ⟨d,hd⟩ := hCuff
    rw [hd,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,axisSet_conjugate]
    rintro _ ⟨y,hy,rfl⟩
    exact (cutOpen_deck Γ A d y).mpr (hAvoidP hy)
  obtain ⟨y,hy⟩ : (axisSet (p : PSL2)).Nonempty := by
    obtain ⟨f,hf,T,hT,hm⟩ := hpAx
    rw [axisSet_eq_range _ f hf T hT hm]
    exact range_nonempty _
  have hxA : x.val ∈ cutOpen Γ A := by
    rw [hOpen]
    exact x.property
  have hInc := same_cut_shore_peripheral_incidence hOpen hsA hsB P₀ Q₀ p q hCusps hCuff
    hpPrim hqPrim hpAx hqAx hAvoidP hAvoidQ x.val hxA x.property y r.val hy hr
  refine ⟨hsA,ConnectedComponents.mk ⟨x.val,hxA⟩,⟨y,hAvoidP hy⟩,hy,?_,?_⟩
  · intro he
    apply hAway
    rw [←hx]
    exact hInc.2.mp he
  · intro j
    rw [←hx] at hLabels
    exact (hLabels j).trans (hInc.1 j).symm

/-- An actual native primitive in the geometric marking orbit of the fixed
word lifts to the reference-cut cover over its original moduli point. Its
same physical cut has exactly the prescribed cusp labels on the shore
opposite the inherited positive cuff. -/
theorem reference_marking_orbit_lifts_actual_rooted_cut
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M : WPSource.GeometricMarkingGroup P)
    (T : BorderedWP.InversePrecompositionAction P (carrierBoundaryLengths k L) M)
    {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (hInt : B.curves.trace γ ⊆ intrinsicInterior B)
    (a : PSLAxis R.val) (S : Finset (Fin k))
    (hFixed : ∀ (σ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))
      (l' : SL2Lift (Deck (BorderedWP.markedImage σ)))
      [DiscreteTopology l'.group] [IsCancelSMul l'.group ℍ],
      let Γ := BorderedWP.markedImage σ
      let e := markedReferenceDeckEquiv σ
      let p := e (P.generator (Fin.natAdd k (0 : Fin 1)))
      ∃ b : PSLAxis Γ,
        b.deck = e a.deck ∧
        let cut : Fin 1 → PSLAxis Γ := fun _ => b
        IsSimpleCut Γ cut ∧
        ∃ (c : Vertex Γ cut) (r : CutPoint Γ cut),
          r.val ∈ axisSet (p : PSL2) ∧
          downstairsComponent Γ cut (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut c ∧
          ∀ j : Fin k, j ∈ S ↔
            downstairsComponent Γ cut (cuspVertex Γ cut (markedCuspPeripherals hL σ) j) =
              downstairsComponent Γ cut c)
    (d : M.geometricAut)
    (hγ : pslConjugateOrInverse (d.val a.deck) (primitiveReferenceWord ρ C γ)) :
    ∃ σ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L),
      (∀ w : Deck R.val, σ.val.hom w = ρ.val.hom (d.val w)) ∧
      BorderedWP.markedImage σ = BorderedWP.markedImage ρ ∧
      referenceCutForget a.deck (referenceCutPoint a.deck σ) = BorderedWP.toModuli ρ ∧
      referenceCutLength a.deck (referenceCutPoint a.deck σ) = B.curves.length γ ∧
      let Γ := BorderedWP.markedImage ρ
      let p := markedReferenceDeckEquiv ρ (P.generator (Fin.natAdd k (0 : Fin 1)))
      let cut : Fin 1 → PSLAxis Γ := fun _ => C.markedAxisEquiv.symm (B.curves.representative γ)
      IsSimpleCut Γ cut ∧
      ∃ (c : Vertex Γ cut) (r : CutPoint Γ cut),
        r.val ∈ axisSet (p : PSL2) ∧
        downstairsComponent Γ cut (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut c ∧
        ∀ j : Fin k, j ∈ S ↔
          downstairsComponent Γ cut (cuspVertex Γ cut (markedCuspPeripherals hL ρ) j) =
            downstairsComponent Γ cut c := by
  let Γ := BorderedWP.markedImage ρ
  let σ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L) :=
    ⟨BorderedWP.precompose P (carrierBoundaryLengths k L) d⁻¹ ρ,T.admissible d⁻¹ ρ⟩
  have hσ (w : Deck R.val) : σ.val.hom w = ρ.val.hom (d.val w) := rfl
  have hΓ : BorderedWP.markedImage σ = Γ := markedImage_eq_of_precomposition ρ σ d hσ
  let l' := sameImageLift hΓ.symm l
  have : DiscreteTopology l'.group := ‹DiscreteTopology l.group›
  have : IsCancelSMul l'.group ℍ := ‹IsCancelSMul l.group ℍ›
  obtain ⟨b,hb,hSplit⟩ := hFixed σ l'
  let e := markedReferenceDeckEquiv ρ
  let w := (C.markedAxisEquiv.symm (B.curves.representative γ)).deck
  have hWord : e (primitiveReferenceWord ρ C γ) = w := e.apply_symm_apply _
  have hMarked : (imageAxis hΓ b).deck = e (d.val a.deck) := by
    apply Subtype.ext
    rw [imageAxis_deck,imageDeckEquiv_read,hb]
    exact hσ a.deck
  have hOrbit : pslConjugateOrInverse (imageAxis hΓ b).deck w := by
    rw [hMarked,←hWord]
    obtain ⟨q,hq | hq⟩ := hγ
    · exact ⟨e q,Or.inl (by simpa only [map_mul,map_inv] using congrArg e hq)⟩
    · exact ⟨e q,Or.inr (by simpa only [map_mul,map_inv] using congrArg e hq)⟩
  have hNative := actual_rootedLabelSplit_of_same_quotient hL ρ d hσ hΓ C γ hs hInt b S hSplit hOrbit
  refine ⟨σ,hσ,hΓ,?_,?_,hNative⟩
  · change BorderedWP.toModuli σ = BorderedWP.toModuli ρ
    symm
    exact Quot.sound ⟨d.val,(M.geometric_mem d.val).mp d.property,1,fun x => by simpa using hσ x⟩
  · change physicalLength (σ.val.hom a.deck) = B.curves.length γ
    rw [hσ,(primitiveReferenceWord_length ρ C γ).2]
    have hLength := WP.V5.Local.CoreMarking.physicalLength_of_conjugateOrInverse Γ _ _ hOrbit
    rw [hMarked,←hWord] at hLength
    exact hLength.symm

end WP.V5.Local.BorderedSource
