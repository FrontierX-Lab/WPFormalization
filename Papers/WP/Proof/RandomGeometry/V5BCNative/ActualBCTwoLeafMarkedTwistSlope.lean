import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafSeparatingTwistTrace
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedRelabelCoordinateFibre

/-! In a classical marked chart of the exact original cuff, the shifted
trace has the physical Fenchel–Nielsen twist slope computed by the BC cell. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

/-- The original cofinite marked quotient contains its literal identity
deck representation with the original cusp labels. -/
def bcOriginalIdentityMarked {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : MarkedRepresentation P := by
  let ρ : Representation R := ⟨(Deck R.val).subtype⟩
  have hRange : ρ.hom.range = Deck R.val := Subgroup.range_subtype _
  let hD : DiscreteTopology ρ.hom.range := hRange.symm ▸ R.val.property.1
  let hT : WP.V5.Local.TorsionFree ρ.hom.range := hRange.symm ▸ R.val.property.2
  have he : representationImage R ρ hD hT = R.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe hRange
  refine ⟨ρ,Subgroup.subtype_injective _,hD,hT,he.symm ▸ R.property,fun _ => Iff.rfl,?_⟩
  exact ⟨Homeomorph.refl ℍ,isotopicToIdentity_refl,fun _ _ => rfl⟩

/-- The same based physical trace is well defined on original marked
classes of representations, by PSL conjugacy invariance. -/
def bcMarkedPhysicalShiftedTrace {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (w : Deck R.val) : MarkedClass P → ℝ :=
  Quot.lift (fun ρ : MarkedRepresentation P => bcPhysicalShiftedTrace (ρ.val.hom w)) (by
    rintro ρ σ ⟨Q,hQ⟩
    rw [hQ w]
    simpa only [inv_inv] using (bc_physical_shifted_trace_conjugate (ρ.val.hom w) Q⁻¹).symm)

set_option maxHeartbeats 750000 in
-- The selected native cuff and the identity representation use dependent original labels.
set_option backward.isDefEq.respectTransparency false in
/-- In the original classical physical chart the literal two-leaf
crossing trace has absolute twist derivative equal to its BC speed. -/
theorem exists_actual_bc_two_leaf_marked_twist_slope (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t := actualBCTwoLeafTree p
    let D := R.geometry.atlas
    let H := R.geometry.holonomy
    let T := actualBCTwoLeafCofinite p R
    let P : PeripheralSystem T.val 4 := R.cusps.peripheral
    let i : Fin (pantsDimension 0 4) := ⟨0,by decide⟩
    let r : OpeningFoldIndex t := ⟨addressVertex (.inl t) [true] (by rfl),by rfl⟩
    let o : OpeningFoldIndex t := ⟨rootVertex (.inl t),by rfl⟩
    let w := actualFiniteLeafDeck D H o * actualFiniteLeafDeck D H r
    ∃ E : ReferencePants T P 0, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ F : ClassicalFNCoordinates E,
        let z := F.chart (toMarkedClass (bcOriginalIdentityMarked P))
        HasDerivAt (fun s => bcMarkedPhysicalShiftedTrace P w
          (F.chart.symm (borderedFNTwistCoordinate i z s))) (ε*bcTwoLeafAxialTraceSpeed p) 0 := by
  intro t D H T P i r o w
  obtain ⟨E,A,hN,hSep,ε,hε,hDeriv⟩ := exists_actual_bc_two_leaf_separating_twist_trace p hp R
  refine ⟨E,ε,hε,?_⟩
  intro F
  let ρ := bcOriginalIdentityMarked P
  let z := F.chart (toMarkedClass ρ)
  let σ (s : ℝ) : MarkedRepresentation P := (F.physicalTwists ρ i s).choose
  have hT (s : ℝ) : PhysicalTwistRelation E i ρ (σ s) s :=
    (F.physicalTwists ρ i s).choose_spec.1
  have hSame (s : ℝ) : SeparatingTwistRelation (E.sides i) ρ.val (σ s).val A s := by
    obtain ⟨B,hB | ⟨S,_,_⟩⟩ := hT s
    · have h := hB.2
      have hFrame := actual_twist_translation_eq_of_normalizations A B _ hN.1
        (hN.2.symm.trans h.1.2) s
      exact ⟨hN,h.2.1,fun d => by rw [hFrame]; exact h.2.2 d⟩
    · exact (hSep.1 S.stableLetter S.sideImage).elim
  have hZ (s : ℝ) : F.chart (toMarkedClass (σ s)) = borderedFNTwistCoordinate i z s :=
    Subtype.ext (F.actualTwist ρ (σ s) i s (hT s))
  have hD := hDeriv (fun s => (σ s).val) hSame
  apply hD.congr_of_eventuallyEq
  filter_upwards with s
  rw [←hZ,F.chart.symm_apply_apply]
  rfl

end WP.V5.Brownian.BC.FiniteForestGeometry
