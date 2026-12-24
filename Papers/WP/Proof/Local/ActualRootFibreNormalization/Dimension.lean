import Papers.WP.Proof.Local.ActualRootFibreNormalization.Slots
import Papers.WP.Proof.Local.ActualCutOrbitalFibreWP.Source

/-! The already-proved actual zero-face WP integral is consumed across
ONLY the finite exact boundary-count equality. The supplied complete label
equivalence fixes literal physical slots; no chosen source decoder is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.RootFibre
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.AllFaceOrbital

/-- A fixed complete finite boundary relabelling with its exact dimension
and physical-vector equations supplies the SAME root WP integral and physical
volume-times-average, with one genuine WP map before ALL signed tests. -/
theorem actual_face_wp_integrals_equiv_dimension
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (h n a k:ℕ) (st:WP.Stable h n) (hk:1≤k) (hDim:n=a+k)
    (Z:Set (Fin n)) (lab:Fin (a+k)≃Fin n)
    (hSort:∀i,lab i∈Z↔i.val<a)
    (F:(ℝ→ℝ)→ℝ→TotalModuli (W0.typeData h n st).referencePeripheral Z→ℝ)
    (hValue:∀(f:ℝ→ℝ)(T:ℝ)
      (t:TotalRepresentation (W0.typeData h n st).referencePeripheral Z)
      (p:MarkedCarrierPoint W0)(C:PSL2),
      t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
        (markedImage p.representation).val.group →
      F f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)
    (L:LengthFace n Z) (y:Fin k→ℝ) (hy:∀i,0<y i)
    (hFace:L.val∘lab=carrierBoundaryLengths a y) :
    ∃e:G.Moduli h n L.val≃ᵐG.Moduli h (a+k) (carrierBoundaryLengths a y),
      MeasurePreserving e (G.wpMeasure h n L.val)
        (G.wpMeasure h (a+k) (carrierBoundaryLengths a y)) ∧
      ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
        (∀Y,F f T (moduliSlice (W0.typeData h n st).referencePeripheral L
          (((Slices.typeSource h n st).toOriginal L.val L.nonnegative).symm Y))=
          huangFillingOrbital (M.realize h a k (hDim ▸ st) y hy (e Y)) f T) ∧
        Integrable (fun Y=>F f T (moduliSlice (W0.typeData h n st).referencePeripheral L
          (((Slices.typeSource h n st).toOriginal L.val L.nonnegative).symm Y)))
          (G.wpMeasure h n L.val) ∧
        (∫Y,F f T (moduliSlice (W0.typeData h n st).referencePeripheral L
          (((Slices.typeSource h n st).toOriginal L.val L.nonnegative).symm Y))
          ∂G.wpMeasure h n L.val)=
        wpVolume G h n L.val*huangCarrierFibre G M h a k (hDim ▸ st) y f T :=by
  subst n
  have he:sortedSlots lab L=y:=by
    funext i
    have hv:=congrFun hFace (Fin.natAdd a i)
    simpa only [Function.comp_apply,carrierBoundaryLengths,Fin.append_right,sortedSlots] using hv
  subst y
  obtain ⟨e,hMP,hOut⟩:=WP.V5.CutOrbitalFibreWP.actual_face_wp_integrals
    W0 Slices M N h a k st hk Z lab hSort F hValue L
  have hVol:wpVolume G h (a+k) L.val=
      wpVolume G h (a+k) (carrierBoundaryLengths a (sortedSlots lab L)):=by
    unfold wpVolume
    have hm:=hMP.measure_preimage MeasurableSet.univ
    simpa only [preimage_univ] using congrArg ENNReal.toReal hm
  refine ⟨e,hMP,?_⟩
  intro f T B hf
  obtain ⟨hEq,hi,hI⟩:=hOut f T B hf
  refine ⟨hEq,hi,?_⟩
  rw [hVol]
  exact hI

end WP.V5.RootFibre
