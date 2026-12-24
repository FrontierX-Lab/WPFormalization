import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldAtlasOverlap
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.Target
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SymplecticCoordinateVolume

/-! Transfer of the genuine orbifold measure under transport of the actual
marked Fenchel–Nielsen measure and the actual mapping-class action. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

universe u v w
namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.Statements

variable {Pψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} {S : ClassicalWPTypeSource B g n hs}

theorem mappingClass_countable (F : ClassicalAuxiliaryFamily S)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Countable (MappingClass S.referencePeripheral S.markingGroup) := by
  let P := S.referencePeripheral
  let C := F.action L hL
  let O := F.charts L hL
  let V := O.domain 0
  let H := BorderedWP.actualStabilizer P L C (O.centre 0)
  let : SecondCountableTopology (BorderedWP.MarkedClass P L) :=
    (F.coordinates L hL).chart.isEmbedding.secondCountableTopology
  let : MulAction (MappingClass P S.markingGroup) (BorderedWP.MarkedClass P L) := C.action
  let : Finite H := O.stabilizer_finite 0
  exact orbitChart_group_countable C.continuous V (O.domain_open 0) ⟨O.centre 0,O.centre_mem 0⟩
    H (O.invariant 0) (O.separated 0)

theorem moduli_measurePreserving_of_marked
    (F : ClassicalAuxiliaryFamily S) {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling S.referencePeripheral sigma)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hMarked : MeasurePreserving (r.markedHomeomorph S.referencePeripheral L)
      (BorderedWP.markedFNMeasure (F.coordinates L hL))
      (BorderedWP.markedFNMeasure (F.coordinates (L ∘ sigma) (fun i => hL (sigma i))))) :
    MeasurePreserving (r.moduliHomeomorph S.referencePeripheral L)
      (F.measure L hL) (F.measure (L ∘ sigma) (fun i => hL (sigma i))) := by
  classical
  let P := S.referencePeripheral
  let M := S.markingGroup
  let K := MappingClass P M
  let L' := L ∘ sigma
  let hL' : ∀ i, 0 ≤ L' i := fun i => hL (sigma i)
  let T := r.markedHomeomorph P L
  let E := r.moduliHomeomorph P L
  let phi := r.mappingClassRelabel P M
  let C := F.action L hL
  let C' := F.action L' hL'
  let π := BorderedWP.forgetMarking P L
  let π' := BorderedWP.forgetMarking P L'
  let m := BorderedWP.markedFNMeasure (F.coordinates L hL)
  let m' := BorderedWP.markedFNMeasure (F.coordinates L' hL')
  let ν := F.measure L hL
  let ν' := F.measure L' hL'
  let O := F.charts L hL
  let O' := F.charts L' hL'
  let U (i : ℕ) := T '' O.domain i
  let V (i : ℕ) := O'.domain i
  let S₀ (i : ℕ) := BorderedWP.actualStabilizer P L C (O.centre i)
  let SU (i : ℕ) := (S₀ i).map phi.toMonoidHom
  let SV (i : ℕ) := BorderedWP.actualStabilizer P L' C' (O'.centre i)
  let : Countable K := mappingClass_countable F L' hL'
  let : MulAction K (BorderedWP.MarkedClass P L') := C'.action
  have hComm (x : BorderedWP.MarkedClass P L) : π' (T x) = E (π x) :=
    r.forgetMarking_markedHomeomorph P L x
  have hAction (a : K) (x : BorderedWP.MarkedClass P L) :
      T (BorderedWP.move P L C a x) = (phi a) • T x :=
    r.markedHomeomorph_equivariant P L M C C' a x
  have hActionImage (a : K) (W : Set (BorderedWP.MarkedClass P L)) :
      (fun x => (phi a) • x) '' (T '' W) = T '' (BorderedWP.move P L C a '' W) := by
    rw [image_image,image_image]
    exact congrArg (fun f => f '' W) (funext fun x => (hAction a x).symm)
  have hPiU (i : ℕ) : π' '' U i = E '' (π '' O.domain i) := by
    unfold U
    rw [image_image,image_image]
    exact congrArg (fun f => f '' O.domain i) (funext hComm)
  have hU (i : ℕ) : MeasurableSet (U i) :=
    T.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr (O.domain_open i).measurableSet
  have hIU (i : ℕ) : MeasurableSet (π' '' U i) := by
    rw [hPiU]
    exact E.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr (O.image_measurable i)
  have hSU (i : ℕ) : Finite (SU i) := by
    let : Finite (S₀ i) := O.stabilizer_finite i
    exact Finite.of_equiv (S₀ i) (phi.subgroupMap (S₀ i)).toEquiv
  have hUInv (i : ℕ) (a : SU i) : (fun x => a.val • x) '' U i = U i := by
    obtain ⟨b,hb,he⟩ := a.property
    change phi b = a.val at he
    rw [← he,hActionImage,O.invariant i ⟨b,hb⟩]
  have hUSep (i : ℕ) (a : K) (ha : a ∉ SU i) :
      Disjoint ((fun x => a • x) '' U i) (U i) := by
    let b := phi.symm a
    have he : phi b = a := phi.apply_symm_apply a
    have hb : b ∉ S₀ i := fun h => ha ⟨b,h,he⟩
    rw [← he,hActionImage]
    exact (O.separated i b hb).image (T.injective.injOn (s := univ))
      (subset_univ _) (subset_univ _)
  have hCover : (⋃ i, π' '' U i) = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    obtain ⟨x,rfl⟩ := E.surjective y
    obtain ⟨i,hi⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp O.cover x)
    exact mem_iUnion.mpr ⟨i,(hPiU i).symm ▸ ⟨x,hi,rfl⟩⟩
  have hπ' : Measurable π' := BorderedWP.measurable_forgetMarking P L'
  have hνU (i : ℕ) : (Measure.map E ν).restrict (π' '' U i) =
      ((Nat.card (SU i) : ℝ≥0∞))⁻¹ • (m'.restrict (U i)).map π' := by
    have hEq : E ⁻¹' (π' '' U i) = π '' O.domain i := by
      rw [hPiU,Set.preimage_image_eq _ E.injective]
    have hMarkedRestrict : (m'.restrict (U i)) = Measure.map T (m.restrict (O.domain i)) := by
      have hPre : T ⁻¹' U i = O.domain i := Set.preimage_image_eq _ T.injective
      have hTM : MeasurePreserving T m m' := hMarked
      rw [← hTM.map_eq,Measure.restrict_map hTM.measurable (hU i),hPre]
    have hCard : Nat.card (SU i) = Nat.card (S₀ i) := (Nat.card_congr (phi.subgroupMap (S₀ i)).toEquiv).symm
    have hComp : E ∘ π = π' ∘ T := funext (fun x => (hComm x).symm)
    rw [Measure.restrict_map E.continuous.measurable (hIU i),hEq,O.measure_eq i,
      Measure.map_smul _ E.continuous.measurable.aemeasurable,hMarkedRestrict,Measure.map_map hπ' hMarked.measurable,hCard,
      Measure.map_map E.continuous.measurable (BorderedWP.measurable_forgetMarking P L),hComp]
  refine ⟨E.continuous.measurable,?_⟩
  exact orbitAtlas_measure_unique m' π' hπ' C'.orbit_fibres O'.marked_invariant
    (Measure.map E ν) ν' U V SU SV hSU O'.stabilizer_finite hU
    (fun i => (O'.domain_open i).measurableSet) hIU O'.image_measurable
    hUInv hUSep O'.invariant O'.separated hCover O'.cover hνU O'.measure_eq

theorem stable_boundary_relabel_of_marked_transport (W : ClassicalWPSource B)
    (Slices : ClassicalBorderedSlices W) (g n : ℕ) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (sigma : Equiv.Perm (Fin n))
    (r : PeripheralRelabelling (W.typeData g n hs).referencePeripheral sigma)
    (hMarked : let F := (Slices.typeSource g n hs).family
      MeasurePreserving (r.markedHomeomorph (W.typeData g n hs).referencePeripheral L)
        (BorderedWP.markedFNMeasure (F.coordinates L hL))
        (BorderedWP.markedFNMeasure (F.coordinates (L ∘ sigma) (fun i => hL (sigma i))))) :
      ∃ e : G.Moduli g n L ≃ᵐ G.Moduli g n (L ∘ sigma),
        MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n (L ∘ sigma)) ∧
        ∀ (rho : BorderedWP.MarkedRepresentation (W.typeData g n hs).referencePeripheral L)
          (tau : BorderedWP.MarkedRepresentation (W.typeData g n hs).referencePeripheral (L ∘ sigma)),
          e ((Slices.typeSource g n hs).toOriginal L hL (BorderedWP.toModuli rho)) =
            (Slices.typeSource g n hs).toOriginal (L ∘ sigma) (fun i => hL (sigma i))
              (BorderedWP.toModuli tau) →
          ∃ C : PSL2, (BorderedWP.markedImage rho).val.group.map (MulAut.conj C).toMonoidHom =
            (BorderedWP.markedImage tau).val.group := by
  let P := (W.typeData g n hs).referencePeripheral
  let B := Slices.typeSource g n hs
  let F := B.family
  let l := B.toOriginal L hL
  let t := B.toOriginal (L ∘ sigma) (fun i => hL (sigma i))
  let m := (r.moduliHomeomorph P L).toMeasurableEquiv
  refine ⟨(l.symm.trans m).trans t,?_ ,?_⟩
  · exact (B.measure_preserving _ _).comp
      ((moduli_measurePreserving_of_marked F r L hL hMarked).comp ((B.measure_preserving L hL).symm l))
  · intro rho tau h
    have he : r.moduliHomeomorph P L (BorderedWP.toModuli rho) = BorderedWP.toModuli tau := by
      change t (m (l.symm (l (BorderedWP.toModuli rho)))) = t (BorderedWP.toModuli tau) at h
      rw [l.symm_apply_apply] at h
      exact t.injective h
    exact r.moduliHomeomorph_image_group_conjugacy P L rho tau he

/-- The remaining analytic condition for the exact original WP relabelling
is a symplectic derivative of the physical FN transition. The geometric
homeomorphism and all stabilizer and measure descent are already constructed. -/
theorem stable_boundary_relabel_of_symplectic_transitions (W : ClassicalWPSource B)
    (Slices : ClassicalBorderedSlices W) (g n : ℕ) (hs : WP.Stable g n)
    (hSymplectic : ∀ (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (sigma : Equiv.Perm (Fin n)),
      ∃ (r : PeripheralRelabelling (W.typeData g n hs).referencePeripheral sigma)
        (d : FNCoordinateSpace g n → FNCoordinateSpace g n →L[ℝ] FNCoordinateSpace g n),
        let F := (Slices.typeSource g n hs).family
        let C₀ := F.coordinates L hL
        let C₁ := F.coordinates (L ∘ sigma) (fun i => hL (sigma i))
        let t := (C₀.chart.symm.trans
          (r.markedHomeomorph (W.typeData g n hs).referencePeripheral L)).trans C₁.chart
        (∀ x ∈ fnPositiveCone g n,
          HasFDerivWithinAt (coordinateExtend t) (d x) (fnPositiveCone g n) x) ∧
        ∀ x ∈ fnPositiveCone g n,
          LinearMap.toMatrix (fnCoordinateBasis g n) (fnCoordinateBasis g n) (d x).toLinearMap ∈
            Matrix.symplecticGroup (Fin (pantsDimension g n)) ℝ) :
    StableBoundaryRelabelTarget W Slices g n hs := by
  intro L hL sigma
  obtain ⟨r,d,hd,hS⟩ := hSymplectic L hL sigma
  let F := (Slices.typeSource g n hs).family
  let C₀ := F.coordinates L hL
  let C₁ := F.coordinates (L ∘ sigma) (fun i => hL (sigma i))
  exact stable_boundary_relabel_of_marked_transport W Slices g n hs L hL sigma r
    (bordered_markedFNMeasure_preserved_of_symplectic C₀ C₁ _ d hd hS)

#print axioms mappingClass_countable
#print axioms moduli_measurePreserving_of_marked
#print axioms stable_boundary_relabel_of_marked_transport
#print axioms stable_boundary_relabel_of_symplectic_transitions

end WP.V5.BoundaryRelabelProposal
