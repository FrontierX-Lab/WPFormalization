import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.AnyDimension
import Papers.WP.Proof.External.SourceIdentifiedIntrinsicFibre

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

/-- The physical WP volume restores the actual unnormalized AH integral,
including zero-mass fibres, for EVERY stable carrier genus. -/
theorem filling_integral_eq_volume_mul_average
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G) (h a k:ℕ) (st:WP.Stable h (a+k))
    (x:Fin k→ℝ) (hx:∀i,0<x i) (f:ℝ→ℝ) (T:ℝ) :
    (∫Y,huangFillingOrbital (M.realize h a k st x hx Y) f T
      ∂G.wpMeasure h (a+k) (carrierBoundaryLengths a x))=
    wpVolume G h (a+k) (carrierBoundaryLengths a x)*huangCarrierFibre G M h a k st x f T:=by
  simp only [huangCarrierFibre,dite_eq_left hx]
  by_cases hv:wpVolume G h (a+k) (carrierBoundaryLengths a x)=0
  · have hm:G.wpMeasure h (a+k) (carrierBoundaryLengths a x)=0:=
      Measure.measure_univ_eq_zero.mp <|
        ((ENNReal.toReal_eq_zero_iff _).mp hv).resolve_right
          (G.finite_volume _ _ _ st (carrier_lengths_nonnegative a x hx))
    simp only [hm,integral_zero_measure,zero_div,mul_zero]
  · exact (mul_div_cancel₀ _ hv).symm

/-- The intermediate F/hValue are OWN outputs of the actual joint family.
The public producer below supplies them. ONE genuine geometric WP map
precedes ALL tests, and the resulting integral retains the full volume. -/
theorem actual_face_wp_integrals
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (h a k:ℕ) (st:WP.Stable h (a+k)) (hk:1≤k)
    (Z:Set (Fin (a+k))) (sigma:Equiv.Perm (Fin (a+k)))
    (hSort:∀i,sigma i∈Z↔i.val<a)
    (F:(ℝ→ℝ)→ℝ→TotalModuli (W0.typeData h (a+k) st).referencePeripheral Z→ℝ)
    (hValue:∀(f:ℝ→ℝ)(T:ℝ)
      (t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z)
      (p:MarkedCarrierPoint W0)(C:PSL2),
      t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
        (markedImage p.representation).val.group →
      F f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)
    (L:LengthFace (a+k) Z) :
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
  let y:=sortedSlots sigma L
  have hy:∀i,0<y i:=sortedSlots_positive sigma hSort L
  have hex:=BoundaryRelabelProposal.Classical.stable_boundary_relabel W0 Slices h (a+k) st
    L.val L.nonnegative sigma
  let geom (V:{v:Fin (a+k)→ℝ //∀i,0≤v i}):Prop:=
    ∃e:G.Moduli h (a+k) L.val≃ᵐG.Moduli h (a+k) V.val,
      MeasurePreserving e (G.wpMeasure h (a+k) L.val) (G.wpMeasure h (a+k) V.val) ∧
      ∀(rho:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral L.val)
        (tau:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral V.val),
        e ((Slices.typeSource h (a+k) st).toOriginal L.val L.nonnegative (toModuli rho))=
          (Slices.typeSource h (a+k) st).toOriginal V.val V.property (toModuli tau) →
        ∃C:PSL2,(markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=
          (markedImage tau).val.group
  have hg:geom ⟨L.val∘sigma,fun i=>L.nonnegative (sigma i)⟩:=hex
  have hv:(⟨L.val∘sigma,fun i=>L.nonnegative (sigma i)⟩:
      {v:Fin (a+k)→ℝ //∀i,0≤v i})=
      ⟨carrierBoundaryLengths a y,carrier_lengths_nonnegative a y hy⟩:=
    Subtype.ext (sorted_vector sigma hSort L)
  rw [hv] at hg
  obtain ⟨e,hMP,hGeom⟩:=hg
  refine ⟨e,hMP,?_⟩
  intro f T B hf
  have hPointwise (Y:G.Moduli h (a+k) L.val):
      F f T (moduliSlice (W0.typeData h (a+k) st).referencePeripheral L
        (((Slices.typeSource h (a+k) st).toOriginal L.val L.nonnegative).symm Y))=
      huangFillingOrbital (M.realize h a k st y hy (e Y)) f T:=by
    let q:=((Slices.typeSource h (a+k) st).toOriginal L.val L.nonnegative).symm Y
    obtain ⟨rho,hrho⟩:∃rho:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral L.val,
      toModuli rho=q:=Quot.exists_rep q
    have hr:(Slices.typeSource h (a+k) st).toOriginal L.val L.nonnegative (toModuli rho)=Y:=by
      rw [hrho]
      exact ((Slices.typeSource h (a+k) st).toOriginal _ _).apply_symm_apply Y
    let q':=((Slices.typeSource h (a+k) st).toOriginal _
      (carrier_lengths_nonnegative a y hy)).symm (e Y)
    obtain ⟨tau,htau⟩:∃tau:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral
        (carrierBoundaryLengths a y),toModuli tau=q':=Quot.exists_rep q'
    have ht:(Slices.typeSource h (a+k) st).toOriginal _
        (carrier_lengths_nonnegative a y hy) (toModuli tau)=e Y:=by
      rw [htau]
      exact ((Slices.typeSource h (a+k) st).toOriginal _ _).apply_symm_apply (e Y)
    obtain ⟨C,hC⟩:=hGeom rho tau (by rw [hr,ht])
    let tr:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z:=
      ⟨(L,rho.val),rho.property⟩
    let p:MarkedCarrierPoint W0:=⟨h,a,k,st,y,hy,tau⟩
    have hs:moduliSlice (W0.typeData h (a+k) st).referencePeripheral L
        (((Slices.typeSource h (a+k) st).toOriginal L.val L.nonnegative).symm Y)=Quot.mk _ tr:=by
      rw [←hr,MeasurableEquiv.symm_apply_apply]
      rfl
    rw [hs,hValue f T tr p C hC]
    change huangFillingOrbital (M.realize h a k st y hy
      ((Slices.typeSource h (a+k) st).toOriginal _ (carrier_lengths_nonnegative a y hy)
        (toModuli tau))) f T=_
    rw [ht]
  obtain ⟨_K,_hK,hIntrinsic⟩:=Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W0 Slices M N
  have hi:=((hIntrinsic h a k st hk f T B hf).2 y hy).1
  have hFun:(fun Y=>F f T (moduliSlice (W0.typeData h (a+k) st).referencePeripheral L
      (((Slices.typeSource h (a+k) st).toOriginal L.val L.nonnegative).symm Y)))=
      (fun Y=>huangFillingOrbital (M.realize h a k st y hy (e Y)) f T):=funext hPointwise
  refine ⟨hPointwise,?_,?_⟩
  · rw [hFun]
    exact (hMP.integrable_comp_emb e.measurableEmbedding).mpr hi
  · rw [integral_congr_ae (Filter.Eventually.of_forall hPointwise)]
    exact (hMP.integral_comp e.measurableEmbedding
      (fun Y=>huangFillingOrbital (M.realize h a k st y hy Y) f T)).trans
      (filling_integral_eq_volume_mul_average M h a k st y hy f T)

end WP.V5.CutOrbitalFibreWP
