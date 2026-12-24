import Papers.WP.Proof.Local.TwoRootPositiveSource.RootCaps
import Papers.WP.Proof.Local.TwoRootPhysicalEdges.Volume

/-! Every actual unselected child WP mass is transported ONCE by the
same whole joint descriptor isomorphism. No geometric model is replaced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.JointPositiveKernel
open WP.External WP.V5.GenuineChildCut
variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  {n r : ℕ} (D E : MulticurveCutData n r)

/-- Complete labelled component product away from BOTH actual roots. -/
theorem outside_volume_product_eq (I : D.Isomorphism E)
    (st : ∀v,WP.Stable (D.genus v) (D.boundaryCount v))
    (x : Fin r→ℝ) (hx : ∀e,0≤x e) (c d : Fin D.components) :
    (∏v∈(Finset.univ.erase c).erase d,
      wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v))=
      ∏w∈(Finset.univ.erase (I.vertexEquiv c)).erase (I.vertexEquiv d),
        wpVolume G (E.genus w) (E.boundaryCount w) (E.boundaryLengths x w):=by
  have hm : ((Finset.univ.erase c).erase d).map I.vertexEquiv.toEmbedding=
      (Finset.univ.erase (I.vertexEquiv c)).erase (I.vertexEquiv d):=by simp
  calc
    _=(∏v∈(Finset.univ.erase c).erase d,
        wpVolume G (E.genus (I.vertexEquiv v)) (E.boundaryCount (I.vertexEquiv v))
          (E.boundaryLengths x (I.vertexEquiv v))):=by
      apply Finset.prod_congr rfl
      intro v _hv
      exact I.wpVolume_eq G x hx st v
    _=_:=by rw [←hm,Finset.prod_map];rfl

/-- Finite actual masses, not probabilities: the exact NN outside mass
product is the ofReal of its actual geometric WP volume product. -/
theorem outside_mass_eq_ofReal_volumes
    (st : ∀v,WP.Stable (D.genus v) (D.boundaryCount v))
    (x : Fin r→ℝ) (hx : ∀e,0≤x e) (c d : Fin D.components) :
    (∏v∈(Finset.univ.erase c).erase d,
      G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v) univ)=
      ENNReal.ofReal (∏v∈(Finset.univ.erase c).erase d,
        wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v)):=by
  unfold wpVolume
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
  apply Finset.prod_congr rfl
  intro v _hv
  exact (ENNReal.ofReal_toReal
    (G.finite_volume _ _ _ (st v) (D.boundaryLengths_nonneg x hx v))).symm

/-- Genuine same-cut outside NN mass transport, retaining ALL vertices. -/
theorem outside_mass_product_eq (I : D.Isomorphism E)
    (st : ∀v,WP.Stable (D.genus v) (D.boundaryCount v))
    (x : Fin r→ℝ) (hx : ∀e,0≤x e) (c d : Fin D.components) :
    (∏v∈(Finset.univ.erase c).erase d,
      G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v) univ)=
      ∏w∈(Finset.univ.erase (I.vertexEquiv c)).erase (I.vertexEquiv d),
        G.wpMeasure (E.genus w) (E.boundaryCount w) (E.boundaryLengths x w) univ:=by
  rw [outside_mass_eq_ofReal_volumes G D st x hx c d,
    outside_mass_eq_ofReal_volumes G E (I.stable st) x hx (I.vertexEquiv c) (I.vertexEquiv d),
    outside_volume_product_eq G D E I st x hx c d]

end WP.V5.Stage1.JointPositiveKernel
