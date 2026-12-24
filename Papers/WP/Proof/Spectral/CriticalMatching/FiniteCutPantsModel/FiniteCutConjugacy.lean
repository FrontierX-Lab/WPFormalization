import Papers.WP.Proof.Local.MarkedReference.Classical
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.LiftedCoreArea
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspConjugacy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Stage1.FiniteCutPantsModel
open Set
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.CoreMarking WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Spectral.MarkedTwoCuspProof WP.V5.Spectral.FunnelPingPongProof
open scoped UpperHalfPlane MatrixGroups

/-- ANY genuine actual finite cut with its literal core/group data yields
an actual mixed marked representation over the FIXED cofinite reference.
There is no word support, supportcluster or model-isometry premise. -/
theorem finite_cut_marked_representation (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z∈FiniteCut.cutOpen Delta F)
    (hgroup : FiniteCut.pieceGroup Delta F z=l.group)
    (hdomain : FiniteCut.pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
    {a k g : ℕ} (Q : PeripheralSystem Gamma a) (bd : BoundarySystem Gamma k)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val (a+k)) (pants : ReferencePants R P g)
    (hg : OriginalBD.geometricGenus Delta F z hz hf hs hd=g) :
    ∃ rho : MarkedRepresentation P (Fin.append (fun _ : Fin a => (0:ℝ)) bd.lengths),
      markedImage rho=Gamma := by
  obtain ⟨M⟩ := Classical.fixed_reference_marking Gamma l Delta hf F hs hd z hz hgroup hdomain Q bd R P pants hg
  obtain ⟨hInt,hFinite⟩ := finite_cut_core_normal_data Gamma l Delta hf F z hz hgroup hdomain
  exact ⟨M.markedRepresentation hInt hFinite,M.markedImage_eq hInt hFinite⟩

/-- The actual two-cusp/one-boundary marked finite cut has the literal Fs
PSL group at its FULL physical boundary period. All target group identity
is proved by the existing Goldman normalization, not a source field. -/
theorem finite_cut_pants_conjugacy (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z∈FiniteCut.cutOpen Delta F)
    (hgroup : FiniteCut.pieceGroup Delta F z=l.group)
    (hdomain : FiniteCut.pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
    (Q : PeripheralSystem Gamma 2) (bd : BoundarySystem Gamma 1)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (pants : ReferencePants R P 0)
    (hg : OriginalBD.geometricGenus Delta F z hz hf hs hd=0) :
    ∃ C : PSL2,Gamma.val.group.map (MulAut.conj C).toMonoidHom=
      (sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)).val.group := by
  obtain ⟨rho,hImage⟩ := finite_cut_marked_representation Gamma l Delta hf F hs hd z hz hgroup hdomain Q bd R P pants hg
  obtain ⟨C,hC,_hCuff⟩ := marked_two_cusp_conjugacy R P pants bd.lengths bd.lengths_pos rho
  rw [hImage] at hC
  exact ⟨C,hC⟩

end WP.V5.Stage1.FiniteCutPantsModel
