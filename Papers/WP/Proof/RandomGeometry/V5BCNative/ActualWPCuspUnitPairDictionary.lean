import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCuspUnitPairTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw

/-! The actual WP dictionary transports both unit-horocycle marks
through one and the same complete quotient isometry. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Brownian.BC

open WP.V5.Brownian.BC.Geometry Common WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.External WP.External.HyperbolicPacking

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N+2)}
  {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}

/-- The two labelled actual WP unit horocycles have the same distance
infimum as their two literal marks on the encoded original finite
surface. The dictionary's single frame is used for both cusps. -/
theorem actual_wp_unit_proxy_matches_finite_dictionary_ae
    (D : ClassicalFiniteWPDictionary B N hs W F) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
      ∃ hN : (D.encode X).1.1.numLeaves = N,
      let R := F.realize ⟨(D.encode X).1,ht⟩
      let C := W.sourceCusps X
      ∀ i j : Fin (N+2),
        let i' := Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 i)
        let j' := Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 j)
        liftedLabelledUnitProxyDistance C i j = liftedLabelledUnitProxyDistance R.cusps i' j' := by
  change ∀ᵐ X ∂((G.wpMeasure 0 (N+2) (fun _ => 0) univ)⁻¹ •
    G.wpMeasure 0 (N+2) (fun _ => 0)), _
  apply Measure.ae_smul_measure
  filter_upwards [D.geometry_ae] with X hX
  obtain ⟨ht,hN,a,hGroups,hLabels⟩ := hX
  refine ⟨ht,hN,?_⟩
  let R := F.realize ⟨(D.encode X).1,ht⟩
  let C := W.sourceCusps X
  let Γ := B.group 0 (N+2) hs X
  let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
  have hGroup : Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group := by
    ext g
    constructor
    · rintro ⟨h,hh,rfl⟩
      exact (hGroups h).mp hh
    · intro hg
      have hRewrite : a*(a⁻¹*g*a)*a⁻¹=g := by group
      refine ⟨a⁻¹*g*a,(hGroups _).mpr ?_,hRewrite⟩
      rwa [hRewrite]
  change ∀ i j : Fin (N+2),
    let i' := Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 i)
    let j' := Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 j)
    liftedLabelledUnitProxyDistance C i j = liftedLabelledUnitProxyDistance R.cusps i' j'
  intro i j
  let I := Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 i)
  let J := Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 j)
  obtain ⟨b,hb,hI⟩ := hLabels i
  obtain ⟨c,hc,hJ⟩ := hLabels j
  change liftedLabelledUnitProxyDistance C i j = liftedLabelledUnitProxyDistance R.cusps I J
  exact liftedLabelledUnitProxyDistance_conj C R.cusps a hGroup i j I J ⟨b,hb⟩ ⟨c,hc⟩
    (Or.inl hI) (Or.inl hJ)

end WP.V5.Brownian.BC
