import Papers.WP.Proof.Local.ActualCutOrbitalFibreWP.Geometry

/-! OWN actual zero-face child-WP integral identification. The normal
classical permutation supplies only same-group geometry and measure transport;
actual AH and its physical volume/average normalization are proved here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CutOrbitalFibreWP
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.AllFaceOrbital

/-- ONE actual joint family is supplied before ALL faces and tests.
Every fixed face has a genuine geometric WP map before all tests, yielding
true L1 and the exact PHYSICAL V times normalized average. No arbitrary
observable decoder, F-value premise or fibre-integral conclusion is added
to the normal source. -/
theorem exists_actual_face_wp_family
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (h a k:ℕ) (st:WP.Stable h (a+k)) (hk:1≤k)
    (Z:Set (Fin (a+k))) (sigma:Equiv.Perm (Fin (a+k)))
    (hSort:∀i,sigma i∈Z↔i.val<a) :
    ∃F:(ℝ→ℝ)→ℝ→TotalModuli (W0.typeData h (a+k) st).referencePeripheral Z→ℝ,
      (∀t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z,
        ∃(p:MarkedCarrierPoint W0)(C:PSL2),
          t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
            (markedImage p.representation).val.group) ∧
      (∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →Measurable (F f T)) ∧
      (∀(f:ℝ→ℝ)(T:ℝ)
        (t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z)
        (p:MarkedCarrierPoint W0)(C:PSL2),
        t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
          (markedImage p.representation).val.group →
        F f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T) ∧
      ∀L:LengthFace (a+k) Z,
    ∃e:G.Moduli h (a+k) L.val≃ᵐ
      G.Moduli h (a+k) (carrierBoundaryLengths a (sortedSlots sigma L)),
      MeasurePreserving e (G.wpMeasure h (a+k) L.val)
        (G.wpMeasure h (a+k) (carrierBoundaryLengths a (sortedSlots sigma L))) ∧
      ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
        (∀Y,F f T (moduliSlice (W0.typeData h (a+k) st).referencePeripheral L
          (((Slices.typeSource h (a+k) st).toOriginal L.val L.nonnegative).symm Y))=
          huangFillingOrbital (M.realize h a k st (sortedSlots sigma L)
            (sortedSlots_positive sigma hSort L) (e Y)) f T) ∧
        Integrable (fun Y=>F f T (moduliSlice (W0.typeData h (a+k) st).referencePeripheral L
          (((Slices.typeSource h (a+k) st).toOriginal L.val L.nonnegative).symm Y)))
          (G.wpMeasure h (a+k) L.val) ∧
        (∫Y,F f T (moduliSlice (W0.typeData h (a+k) st).referencePeripheral L
          (((Slices.typeSource h (a+k) st).toOriginal L.val L.nonnegative).symm Y))
          ∂G.wpMeasure h (a+k) L.val)=
        wpVolume G h (a+k) (carrierBoundaryLengths a (sortedSlots sigma L))*
          huangCarrierFibre G M h a k st (sortedSlots sigma L) f T :=by
  have hPos:∃i,i∉Z:=by
    let j:Fin k:=⟨0,lt_of_lt_of_le Nat.zero_lt_one hk⟩
    refine ⟨sigma (Fin.natAdd a j),?_⟩
    intro hz
    have h:=(hSort (Fin.natAdd a j)).mp hz
    change a+j.val<a at h
    omega
  obtain ⟨F,hPoint,hMeas,hValue⟩:=exists_actual_joint_orbital_family W0 Slices M N
    h (a+k) st Z hPos
  exact ⟨F,hPoint,hMeas,hValue,fun L=>actual_face_wp_integrals W0 Slices M N
    h a k st hk Z sigma hSort F hValue L⟩

end WP.V5.CutOrbitalFibreWP
