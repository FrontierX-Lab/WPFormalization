import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.Face
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.Classical

/-! The existing ordinary geometric WP map supplies pointwise actual
representations. No joint measurability of those choices is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical
namespace WP.V5.AllFaceOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

/-- Every actual raw marked representation is identified with a cusp-first
source representation at its literal permuted vector. The existential
witnesses are genuine homomorphisms/conjugators, not arbitrary decoders. -/
theorem exists_sorted_representation
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (h a k:ℕ) (st:WP.Stable h (a+k))
    (L:Fin (a+k)→ℝ) (hL:∀i,0≤L i)
    (rho:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral L)
    (sigma:Equiv.Perm (Fin (a+k))) (y:Fin k→ℝ) (hy:∀i,0<y i)
    (hface:L∘sigma=carrierBoundaryLengths a y) :
    ∃tau:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral (carrierBoundaryLengths a y),
      ∃C:PSL2,rho.val.hom.range.map (MulAut.conj C).toMonoidHom=
        (markedImage tau).val.group := by
  have hex:=BoundaryRelabelProposal.Classical.stable_boundary_relabel W0 Slices h (a+k) st L hL sigma
  let geom (V:{v:Fin (a+k)→ℝ //∀i,0≤v i}):Prop:=
    ∃e:G.Moduli h (a+k) L≃ᵐG.Moduli h (a+k) V.val,
      MeasurePreserving e (G.wpMeasure h (a+k) L) (G.wpMeasure h (a+k) V.val) ∧
      ∀(r:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral L)
        (s:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral V.val),
        e ((Slices.typeSource h (a+k) st).toOriginal L hL (toModuli r))=
          (Slices.typeSource h (a+k) st).toOriginal V.val V.property (toModuli s) →
        ∃C:PSL2,(markedImage r).val.group.map (MulAut.conj C).toMonoidHom=
          (markedImage s).val.group
  have hg:geom ⟨L∘sigma,fun i=>hL (sigma i)⟩:=hex
  have hv:(⟨L∘sigma,fun i=>hL (sigma i)⟩:{v:Fin (a+k)→ℝ //∀i,0≤v i})=
      ⟨carrierBoundaryLengths a y,carrier_lengths_nonnegative a y hy⟩:=Subtype.ext hface
  rw [hv] at hg
  obtain ⟨e,_hMP,hGroup⟩:=hg
  let Y:=e ((Slices.typeSource h (a+k) st).toOriginal L hL (toModuli rho))
  let q:=((Slices.typeSource h (a+k) st).toOriginal
    (carrierBoundaryLengths a y) (carrier_lengths_nonnegative a y hy)).symm Y
  obtain ⟨tau,htau⟩:∃tau:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral
      (carrierBoundaryLengths a y),toModuli tau=q:=Quot.exists_rep q
  have hY:((Slices.typeSource h (a+k) st).toOriginal _
      (carrier_lengths_nonnegative a y hy)) (toModuli tau)=Y:=by
    rw [htau]
    exact ((Slices.typeSource h (a+k) st).toOriginal _ _).apply_symm_apply Y
  exact ⟨tau,hGroup rho tau hY.symm⟩

/-- ONE normally identified pointwise source family is constructed before
ALL orbital tests. Nothing asserts that its representative choice is Borel. -/
theorem exists_face_source_selection
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (h a k:ℕ) (st:WP.Stable h (a+k))
    (Z:Set (Fin (a+k))) (sigma:Equiv.Perm (Fin (a+k)))
    (hSort:∀i,sigma i∈Z↔i.val<a) :
    Nonempty (FaceSourceSelection W0 h a k st Z sigma) := by
  have hpoint (t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z):
      ∃tau:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral
        (carrierBoundaryLengths a (sortedSlots sigma t.val.1)),
      ∃C:PSL2,t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
        (markedImage tau).val.group:=
    exists_sorted_representation W0 Slices h a k st t.val.1.val t.val.1.nonnegative
      ⟨t.val.2,t.property⟩ sigma (sortedSlots sigma t.val.1)
      (sortedSlots_positive sigma hSort t.val.1) (sorted_vector sigma hSort t.val.1)
  choose tau C hC using hpoint
  exact ⟨⟨tau,C,hC⟩⟩

end WP.V5.AllFaceOrbital
