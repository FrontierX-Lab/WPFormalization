import Papers.WP.Proof.Geometry.ActualFiniteCutCusp.FullOrbit
import Papers.WP.Proof.Geometry.Classical.FiniteAreaProperEnd
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.ParabolicImage
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.PrimitiveStabilizer
import Papers.WP.Proof.Geometry.ActualNativeCuspExclusion.Axis

/-! The WHOLE cusp cylinder of ANY true finite-cut core has parabolic
stabilizer and contains no actual positive primitive trace. The proper
sub-end is transferred with every normal end field; no trace is silently
put into a selected cusp tail. Finite generation is a normal intermediate
premise here and is DERIVED by Source.lean for the actual source cuts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.FiniteCutCusp
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry WP.Critical.PantsCluster
open WP.V5.Stage1.NativeCusp WP.V5.Stage1.CyclicFaces WP.V5.Stage1.NativeCuspExclusion
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
variable (Delta:Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (hf:OrbitSurface.area Delta univ≠⊤) (F:Finset (Classes.Primitive Delta))
  (hs:∀a∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta a).axis)
    (Ico 0 (Classes.length Delta a)))
  (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace Delta a) (Classes.trace Delta b))
  (z:ℍ) (hz:z∈cutOpen Delta F)

theorem whole_cusp_stabilizer (hFG:(pieceGroup Delta F z).FG)
    (C:Set ((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).surface.Point) (hC:IsCuspFillingCylinder (OriginalBD.borderedGeometry Delta F z hz hf hs hd) C)
    (x:ℍ) (hx:OrbitSurface.projection (pieceGroup Delta F z) x∈(fullOrbit Delta hf F hs hd z hz) '' C) :
    ∃d:(pieceGroup Delta F z),d≠1 ∧ |Matrix.trace (d:SL(2,ℝ)).val|=2 ∧
      (∀ (eta : (pieceGroup Delta F z)) (m : ℕ), 2 ≤ m → eta ^ m ≠ d) ∧
      MulAction.stabilizer (pieceGroup Delta F z) (connectedComponentIn (OrbitSurface.projection (pieceGroup Delta F z) ⁻¹' ((fullOrbit Delta hf F hs hd z hz) '' C)) x)=
        Subgroup.zpowers d := by
  obtain ⟨⟨e⟩,f,E,hEC⟩:=hC
  let EE:=ambientCuspEnd (fullOrbit Delta hf F hs hd z hz) (fullOrbit_closedEmbedding Delta hf F hs hd z hz) C
    (fullOrbit_cylinder_open Delta hf F hs hd z hz C e) f E hEC
  have hr:range EE.map=(fullOrbit Delta hf F hs hd z hz) '' range E.map:=
    ambientCuspEnd_range (fullOrbit Delta hf F hs hd z hz) (fullOrbit_closedEmbedding Delta hf F hs hd z hz) C
      (fullOrbit_cylinder_open Delta hf F hs hd z hz C e) f E hEC
  have hArea:OrbitSurface.area (pieceGroup Delta F z) (range EE.map)≠⊤:=by
    rw [hr,←fullOrbit_area Delta hf F hs hd z hz]
    exact ne_top_of_le_ne_top ((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).surface.finite_area (measure_mono (subset_univ _))
  let p0:=E.map (Quot.mk loopCircleEndpoint (0:unitInterval),⟨0,by simp⟩)
  obtain ⟨x0,hx0⟩:=OrbitSurface.projection_surjective (pieceGroup Delta F z) ((fullOrbit Delta hf F hs hd z hz) p0)
  have hxE:OrbitSurface.projection (pieceGroup Delta F z) x0∈range EE.map:=by
    rw [hr,hx0]
    exact ⟨p0,mem_range_self _,rfl⟩
  obtain ⟨d,hdNe,hTrace,hPrim,hEnd⟩:=WP.Geometry.Classical.finite_area_proper_end_parabolic
    (pieceGroup Delta F z) hFG _ EE hArea x0 hxE
  rw [hr] at hEnd
  have hxE':OrbitSurface.projection (pieceGroup Delta F z) x0∈(fullOrbit Delta hf F hs hd z hz) '' range E.map:=hr ▸ hxE
  have hxC:OrbitSurface.projection (pieceGroup Delta F z) x0∈(fullOrbit Delta hf F hs hd z hz) '' C:=image_mono hEC hxE'
  let H0:=MulAction.stabilizer (pieceGroup Delta F z) (connectedComponentIn (OrbitSurface.projection (pieceGroup Delta F z) ⁻¹' ((fullOrbit Delta hf F hs hd z hz) '' C)) x0)
  let eJ:=(fullOrbit_isometry Delta hf F hs hd z hz).isEmbedding.homeomorphImage C
  obtain ⟨g,hg⟩:=connected_stabilizer_eq_zpowers_of_cylinder (pieceGroup Delta F z) ((fullOrbit Delta hf F hs hd z hz) '' C) (e.trans eJ) x0 hxC
  let : IsCyclic H0:=(Subgroup.isCyclic_iff_exists_zpowers_eq_top H0).mpr ⟨g,hg.symm⟩
  have hdEnd:d∈MulAction.stabilizer (pieceGroup Delta F z)
      (connectedComponentIn (OrbitSurface.projection (pieceGroup Delta F z) ⁻¹' ((fullOrbit Delta hf F hs hd z hz) '' range E.map)) x0):=by
    rw [hEnd]
    exact Subgroup.mem_zpowers d
  have hdH:d∈H0:=component_stabilizer_mono (pieceGroup Delta F z) _ _ (image_mono hEC) x0 hxE' hdEnd
  have hH:=cyclic_subgroup_containing_primitive_parabolic_eq_zpowers (pieceGroup Delta F z) H0 d hdH hdNe hTrace hPrim
  let : ContractibleSpace unitInterval:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : PathConnectedSpace LoopCircle:=
    (show Function.Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace continuous_quot_mk
  let : PathConnectedSpace ((fullOrbit Delta hf F hs hd z hz) '' C):=(e.trans eJ).pathConnectedSpace
  obtain ⟨b,_hb,hConj⟩:=subregion_stabilizer_deck_conjugacy (pieceGroup Delta F z) ((fullOrbit Delta hf F hs hd z hz) '' C) x0 x hxC hx
  refine ⟨b*d*b⁻¹,?_,?_,WP.Geometry.HyperbolicCusps.primitive_conjugate b d hPrim,?_⟩
  · intro he
    apply hdNe
    apply (MulAut.conj b).injective
    change b*d*b⁻¹=(MulAut.conj b) 1
    rw [map_one]
    exact he
  · change |Matrix.trace (((b:SL(2,ℝ))*(d:SL(2,ℝ))*(b:SL(2,ℝ))⁻¹)).val|=2
    rwa [WP.Geometry.HyperbolicModel.Axial.trace_conjugate]
  · rw [hConj]
    change H0.map (MulAut.conj b).toMonoidHom=_
    rw [hH,MonoidHom.map_zpowers]
    rfl

theorem whole_cusp_no_primitive (hFG:(pieceGroup Delta F z).FG)
    (C:Set ((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).surface.Point) (hC:IsCuspFillingCylinder (OriginalBD.borderedGeometry Delta F z hz hf hs hd) C) (beta:((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).curves.Primitive) :
    ¬((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).curves.trace beta⊆C := by
  intro hBeta
  obtain ⟨⟨e⟩,f,E,hEC⟩:=hC
  have hC0:IsCuspFillingCylinder (OriginalBD.borderedGeometry Delta F z hz hf hs hd) C:=⟨⟨e⟩,f,E,hEC⟩
  let U:=(fullOrbit Delta hf F hs hd z hz) '' C
  let eJ:=(fullOrbit_isometry Delta hf F hs hd z hz).isEmbedding.homeomorphImage C
  let : LocallyPathConnectedSpace unitInterval:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace LoopCircle:=inferInstanceAs (LocallyPathConnectedSpace (Quot loopCircleEndpoint))
  let : LocallyPathConnectedSpace U:=(e.trans eJ).locallyPathConnectedSpace
  let u:=Classes.representative (pieceGroup Delta F z) beta
  have hU (t:ℝ):OrbitSurface.projection (pieceGroup Delta F z) (u.axis t)∈U:=by
    have ht:OrbitSurface.projection (pieceGroup Delta F z) (u.axis t)∈Classes.trace (pieceGroup Delta F z) beta:=
      ⟨u.axis t,mem_range_self t,rfl⟩
    rw [←fullOrbit_trace Delta hf F hs hd z hz beta] at ht
    exact image_mono hBeta ht
  obtain ⟨p,_hpNe,hTrace,_hPrim,hGroup⟩:=whole_cusp_stabilizer Delta hf F hs hd z hz hFG C hC0 (u.axis 0) (hU 0)
  have hm:=primitive_axis_deck_mem_connected_stabilizer (pieceGroup Delta F z) U u hU
  rw [hGroup] at hm
  exact primitive_axis_not_mem_parabolic_powers (pieceGroup Delta F z) p hTrace u hm

end WP.V5.FiniteCutCusp
