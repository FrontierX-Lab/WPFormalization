import Papers.WP.Proof.Spectral.Huang.UnmarkedOrbital.Source

/-! The OWN scalar AH consumer of a normally identified WP geometric map.
The map's group relation has no test, orbital, integral or bound conclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalWPTransport
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.OrbitalPartition

/-- From a real WP measurable equivalence and its actual marked-group
identification, prove literal pointwise AH equality, integrability equivalence,
and equality of the UNNORMALIZED integrals. The geometric e/hGeom are normal
intermediate data, not an AH invariance or integral premise. -/
theorem filling_fibre_of_geometric_map
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (h a k:ℕ) (st:WP.Stable h (a+k))
    (x y:Fin k→ℝ) (hx:∀i,0<x i) (hy:∀i,0<y i)
    (e:G.Moduli h (a+k) (carrierBoundaryLengths a x)≃ᵐ
      G.Moduli h (a+k) (carrierBoundaryLengths a y))
    (hMP:MeasurePreserving e
      (G.wpMeasure h (a+k) (carrierBoundaryLengths a x))
      (G.wpMeasure h (a+k) (carrierBoundaryLengths a y)))
    (hGeom:∀(rho:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral
        (carrierBoundaryLengths a x))
      (tau:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral
        (carrierBoundaryLengths a y)),
      e (nativeSourcePoint Slices h a k st x hx rho)=
        nativeSourcePoint Slices h a k st y hy tau →
      ∃C:PSL2,(markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=
        (markedImage tau).val.group) :
    ∀(f:ℝ→ℝ)(T:ℝ),
      (∀Y,huangFillingOrbital (M.realize h a k st x hx Y) f T=
        huangFillingOrbital (M.realize h a k st y hy (e Y)) f T) ∧
      (Integrable (fun Y=>huangFillingOrbital (M.realize h a k st x hx Y) f T)
        (G.wpMeasure h (a+k) (carrierBoundaryLengths a x)) ↔
       Integrable (fun Y=>huangFillingOrbital (M.realize h a k st y hy Y) f T)
        (G.wpMeasure h (a+k) (carrierBoundaryLengths a y))) ∧
      (∫Y,huangFillingOrbital (M.realize h a k st x hx Y) f T
        ∂G.wpMeasure h (a+k) (carrierBoundaryLengths a x))=
      (∫Y,huangFillingOrbital (M.realize h a k st y hy Y) f T
        ∂G.wpMeasure h (a+k) (carrierBoundaryLengths a y)) ∧
      huangCarrierFibre G M h a k st x f T=huangCarrierFibre G M h a k st y f T := by
  intro f T
  have he (Y:G.Moduli h (a+k) (carrierBoundaryLengths a x)):
      huangFillingOrbital (M.realize h a k st x hx Y) f T=
        huangFillingOrbital (M.realize h a k st y hy (e Y)) f T:=by
    let q:=((Slices.typeSource h (a+k) st).toOriginal
      (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx)).symm Y
    obtain ⟨rho,hrho⟩:∃rho:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral
        (carrierBoundaryLengths a x),toModuli rho=q:=Quot.exists_rep q
    have hr:nativeSourcePoint Slices h a k st x hx rho=Y:=by
      unfold nativeSourcePoint
      rw [hrho]
      exact ((Slices.typeSource h (a+k) st).toOriginal _ _).apply_symm_apply Y
    let q':=((Slices.typeSource h (a+k) st).toOriginal
      (carrierBoundaryLengths a y) (carrier_lengths_nonnegative a y hy)).symm (e Y)
    obtain ⟨tau,htau⟩:∃tau:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral
        (carrierBoundaryLengths a y),toModuli tau=q':=Quot.exists_rep q'
    have ht:nativeSourcePoint Slices h a k st y hy tau=e Y:=by
      unfold nativeSourcePoint
      rw [htau]
      exact ((Slices.typeSource h (a+k) st).toOriginal _ _).apply_symm_apply (e Y)
    obtain ⟨C,hC⟩:=hGeom rho tau (by rw [hr,ht])
    let p:MarkedCarrierPoint W0:=⟨h,a,k,st,x,hx,rho⟩
    let p':MarkedCarrierPoint W0:=⟨h,a,k,st,y,hy,tau⟩
    obtain ⟨_E,_hE,_hb,_hs,hAH⟩:=
      UnmarkedOrbital.actual_group_orbital_invariant W0 Slices M N p p' C hC
    have hEq:=hAH f T
    change huangFillingOrbital (M.realize h a k st x hx (nativeSourcePoint Slices h a k st x hx rho)) f T=
      huangFillingOrbital (M.realize h a k st y hy (nativeSourcePoint Slices h a k st y hy tau)) f T at hEq
    rw [hr,ht] at hEq
    exact hEq
  have hInt:(∫Y,huangFillingOrbital (M.realize h a k st x hx Y) f T
      ∂G.wpMeasure h (a+k) (carrierBoundaryLengths a x))=
      (∫Y,huangFillingOrbital (M.realize h a k st y hy Y) f T
      ∂G.wpMeasure h (a+k) (carrierBoundaryLengths a y)):=by
    rw [integral_congr_ae (Filter.Eventually.of_forall he)]
    exact hMP.integral_comp e.measurableEmbedding
      (fun Y=>huangFillingOrbital (M.realize h a k st y hy Y) f T)
  refine ⟨he,?_,hInt,?_⟩
  · have hfn:(fun Y=>huangFillingOrbital (M.realize h a k st x hx Y) f T)=
        (fun Y=>huangFillingOrbital (M.realize h a k st y hy (e Y)) f T):=funext he
    rw [hfn]
    exact hMP.integrable_comp_emb e.measurableEmbedding
      (g:=fun Y=>huangFillingOrbital (M.realize h a k st y hy Y) f T)
  · have hVol:wpVolume G h (a+k) (carrierBoundaryLengths a x)=
        wpVolume G h (a+k) (carrierBoundaryLengths a y):=by
      unfold wpVolume
      have htotal:=hMP.measure_preimage MeasurableSet.univ
      simpa only [preimage_univ] using congrArg ENNReal.toReal htotal
    simp only [huangCarrierFibre,dite_eq_left hx,dite_eq_left hy]
    rw [hInt,hVol]

end WP.V5.OrbitalWPTransport
