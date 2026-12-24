import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedEscapingEndCatalogue
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm

/-! Assemble the original labelled mixed representation from its genuine
oriented cover, two primitive cusps and the actual waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.ReindexedCut
open WP.V5.Local.MarkedReference (plane_isotopicToIdentity_composition)
open WP.V5.Local.BasedCarrier (axisSet IsAxial)
open WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial.Classification

set_option maxHeartbeats 900000 in
-- The mixed marked representation retains the source peripheral order.
/-- The genuine oriented marked model with two cusps and one positive
waist belongs to the original actual fixed-length representation space. -/
theorem exists_marked_two_cusp_pants_of_escaping_model
    (R : CofiniteSurfaceGroup) (T : SurfaceGroup) (P : PeripheralSystem R.val 3)
    (Q : PeripheralSystem T 2) (l : SL2Lift (Deck T))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (h : OrbitSurface R.val ≃ₜ OrbitSurface T) (d : Fin 3 → l.group)
    (hp : ∀ i (a : l.group) (m : ℕ), 2 ≤ m → a ^ m ≠ d i)
    (hDistinct : ∀ i j, i ≠ j →
      ¬ pslConjugateOrInverse (l.equivalence (d i)) (l.equivalence (d j)))
    (hEsc : ∀ (i : Fin 3) (K : Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group)),
      IsCompact K → ∃ (x : ℍ) (p : Path x (d i • x)), ∀ t,
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (p t) ∉ K)
    (hOrdinary : ∀ i : Fin 2, l.equivalence (d i.castSucc) = Q.generator i)
    (s : ℝ) (hs : 0 < s) (hAxis : IsAxial (l.equivalence (d 2) : PSL2))
    (hLength : physicalLength (l.equivalence (d 2) : PSL2) = s)
    (hWall : axisSet (l.equivalence (d 2) : PSL2) ⊆ frontier (CoreCover.coreDomain (Deck T)))
    (hInterior : (interior (CoreCover.coreDomain (Deck T))).Nonempty)
    (hArea : BorderedWP.convexCoreArea T ≠ ⊤) :
    Nonempty (BorderedWP.MarkedRepresentation P (fun j => if j = 2 then s else 0)) := by
  let L : Fin 3 → ℝ := fun j => if j = 2 then s else 0
  let a := l.equivalence (d 2)
  obtain ⟨F,e,σ,hIso,hF,hLabel⟩ :=
    exists_oriented_marking_matching_escaping_ends R T P l h d hp hDistinct hEsc
  obtain ⟨r⟩ := nonempty_peripheralRelabelling P σ
  let E := r.deck.trans e
  let ρ : Representation R := ⟨(Deck T).subtype.comp E.toMonoidHom⟩
  have hLabels (j : Fin 3) : pslConjugateOrInverse (E (P.generator j)) (l.equivalence (d j)) :=
    pslConjugate_trans (pslConjugate_symm (pslConjugateOrInverse_map e (r.peripheral j))) (hLabel j)
  have hRange : ρ.hom.range = Deck T := by
    change ((Deck T).subtype.comp E.toMonoidHom).range = Deck T
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr E.surjective, Subgroup.map_top,
      Subgroup.range_subtype]
  have hDisc : DiscreteTopology ρ.hom.range := hRange.symm ▸ T.property.1
  have hTF : TorsionFree ρ.hom.range := hRange.symm ▸ T.property.2
  have hImage : representationImage R ρ hDisc hTF = T := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    ext x
    change x ∈ ρ.hom.range ↔ x ∈ Deck T
    rw [hRange]
  have hCusps (b : Deck R.val) : IsParabolicPSL (ρ.hom b) ↔
      ∃ i : Fin 2, PowerClass (P.generator i.castSucc) b := by
    change IsParabolicPSL (E b : PSL2) ↔ _
    constructor
    · intro hb
      obtain ⟨i,c,m,hm,he⟩ := (Q.complete (E b)).mp hb
      have hPower : PowerClass (Q.generator i) (E b) := ⟨c,m,hm,he⟩
      have hI := hLabels i.castSucc
      rw [hOrdinary] at hI
      exact ⟨i,(powerClass_equiv E _ b).mp ((powerClass_of_conjugateOrInverse _ _ _ hI).mp hPower)⟩
    · rintro ⟨i,hPow⟩
      have hI := hLabels i.castSucc
      rw [hOrdinary] at hI
      obtain ⟨c,m,hm,he⟩ := (powerClass_of_conjugateOrInverse _ _ _ hI).mpr
        ((powerClass_equiv E _ b).mpr hPow)
      exact (Q.complete (E b)).mpr ⟨i,c,m,hm,he⟩
  have hZ (i : Fin 2) : L i.castSucc = 0 := by fin_cases i <;> norm_num [L]
  have hPos (i : Fin 3) (hi : 0 < L i) : i = 2 := by
    by_contra hn
    simp [L, hn] at hi
  have hMark : HasGeometricMarking R ρ := by
    refine ⟨r.lift.trans F, plane_isotopicToIdentity_composition r.lift_isotopy hIso,?_⟩
    intro b z
    change F (r.lift ((b : PSL2) • z)) = (e (r.deck b) : PSL2) • F (r.lift z)
    rw [r.lift_equivariant, hF]
  refine ⟨⟨ρ, ?_⟩⟩
  refine {
    nonnegative := fun i => by by_cases hI : i = 2 <;> simp [hI,hs.le]
    faithful := Subtype.val_injective.comp E.injective
    discrete := hDisc
    torsionFree := hTF
    marking := hMark
    cusps := fun b => ?_
    boundary_axial := fun i hi => ?_
    boundary_length := fun i hi => ?_
    boundary_frontier := fun i hi => ?_
    core_interior_nonempty := by rwa [hRange]
    core_finite := by rwa [hImage] }
  · rw [hCusps]
    constructor
    · rintro ⟨i,c,m,hm,he⟩
      exact ⟨i.castSucc,c,m,hZ i,hm,he⟩
    · rintro ⟨i,c,m,hi,hm,he⟩
      refine Fin.lastCases ?_ (fun j => ?_) i hi he
      · intro hLast _
        exact (hs.ne' (by change s = 0 at hLast; exact hLast)).elim
      · intro _ hEq
        exact ⟨j,c,m,hm,hEq⟩
  · have hI := hPos i hi
    subst i
    exact axial_of_conjugateOrInverse _ a (hLabels 2) hAxis
  · have hI := hPos i hi
    subst i
    change physicalLength (E (P.generator 2) : PSL2) = _
    rw [← physicalLength_of_conjugateOrInverse T _ a (hLabels 2),hLength]
    simp
  · have hI := hPos i hi
    subst i
    rw [hRange]
    exact frontier_of_conjugateOrInverse T _ a (hLabels 2) hWall

end WP.V5.BoundaryRelabelProposal
