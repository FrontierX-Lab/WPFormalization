import Papers.WP.Proof.Local.ActualOrbitalBoundedClass.Real
import Papers.WP.Proof.Local.ActualOrbitalTypeBudget.Budget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalBoundedClass
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.OrbitalSlotAverage WP.V5.CutLabCovariance
open WP.V5.RootCuspClass WP.V5.CutEdgeReindex WP.V5.GlobalAllocation
open WP.V5.SourceSlotRealization WP.V5.SourceLabels WP.Critical
open WP.V5.OrbitalClass WP.V5.RootType WP.V5.SlotMatching
open WP.V5.OrbitalTypeBudget

/-- Every term of the actual bounded source expansion is nonnegative for
a nonnegative test; no integrability or expectation statement is assumed. -/
theorem actual_expanded_weight_nonnegative
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G) {n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (g:ℕ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (q:ℕ)(x:PositiveLengths r)(f:ℝ→ℝ)(T:ℝ)(hNonneg:∀z,0≤f z) :
    0≤rootTypeExpandedValue D g hEuler st q
      (fun c=>D.volumeProduct G x.val*rootAverage M D st c x f T):=by
  unfold rootTypeExpandedValue patternRootValue
  dsimp only
  apply Finset.sum_nonneg
  intro k _hk
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro h _hh
  apply Finset.sum_nonneg
  intro a _ha
  apply Finset.sum_nonneg
  intro c _hc
  split_ifs
  · apply Finset.sum_nonneg
    intro p _hp
    apply Finset.sum_nonneg
    intro _A _hA
    exact mul_nonneg (Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg))
      (rootAverage_nonnegative M D st c x f T hNonneg)
  · exact le_rfl

/-- The complete bounded source class/assignment identity in the EXACT NN
normalization of the original ambient WP formula. All finite ofReal sums
are justified by actual nonnegativity before any integral is interchanged. -/
theorem actual_bounded_orbital_class_NN_sum
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {n r:ℕ} (g q:ℕ)
    (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hNonneg:∀z,0≤f z) :
    (∑o:Top.Orbit g n r,Top.coefficient o*
      ENNReal.ofReal (rootTypeExpandedValue (Top.cut o) g (Top.cut_euler o) (Top.cut_stable o) q
        (fun c=>(Top.cut o).volumeProduct G x.val*
          rootAverage M (Top.cut o) (Top.cut_stable o) c x f T)))=
    ∑k:Fin (q+3),(k.val.factorial:ℝ≥0∞)⁻¹*∑h:Fin (q+3),∑a:Fin (q+3),
      if 2*h.val+a.val+k.val≤q+2 then
        ∑p:SlotPattern k.val,∑z:RootCuspAssignments p g h.val a.val (n:=n),
          ∑e:Fin r≃Fin (Fintype.card p.Edge),
            ENNReal.ofReal ((edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
              rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
                (allocated_descriptor_stable p g h.val z.val e) (root p) x f T)
      else 0 :=by
  let E(o:Top.Orbit g n r):ℝ:=rootTypeExpandedValue (Top.cut o) g (Top.cut_euler o)
    (Top.cut_stable o) q (fun c=>(Top.cut o).volumeProduct G x.val*
      rootAverage M (Top.cut o) (Top.cut_stable o) c x f T)
  let W(k h a:Fin (q+3))(p:SlotPattern k.val)
      (z:RootCuspAssignments p g h.val a.val (n:=n))(e:Fin r≃Fin (Fintype.card p.Edge)):ℝ:=
    (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
      rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
        (allocated_descriptor_stable p g h.val z.val e) (root p) x f T
  let R(k h a:Fin (q+3)):ℝ:=if 2*h.val+a.val+k.val≤q+2 then
    ∑p:SlotPattern k.val,∑z:RootCuspAssignments p g h.val a.val (n:=n),
      ∑e:Fin r≃Fin (Fintype.card p.Edge),W k h a p z e else 0
  have hE(o:Top.Orbit g n r):0≤E o:=actual_expanded_weight_nonnegative M _ _ g _ q x f T hNonneg
  have hW(k h a:Fin (q+3))(p:SlotPattern k.val)
      (z:RootCuspAssignments p g h.val a.val (n:=n))(e:Fin r≃Fin (Fintype.card p.Edge)):0≤W k h a p z e:=
    mul_nonneg (Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg))
      (rootAverage_nonnegative M _ _ _ x f T hNonneg)
  have hR(k h a:Fin (q+3)):0≤R k h a:=by
    dsimp only [R]
    split_ifs
    · exact Finset.sum_nonneg (fun p _=>Finset.sum_nonneg (fun z _=>
        Finset.sum_nonneg (fun e _=>hW k h a p z e)))
    · exact le_rfl
  have hCoef(o:Top.Orbit g n r):ENNReal.ofReal ((Top.coefficient o).toReal)=Top.coefficient o:=by
    apply ENNReal.ofReal_toReal
    unfold MulticurveTopology.coefficient
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (Top.cut o).orientationStabilizerIndex_pos.ne')
  have hFactor(k:Fin (q+3)):ENNReal.ofReal ((k.val.factorial:ℝ)⁻¹)=(k.val.factorial:ℝ≥0∞)⁻¹:=by
    rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_natCast]
  have he:(∑o:Top.Orbit g n r,(Top.coefficient o).toReal*E o)=
      ∑k:Fin (q+3),(k.val.factorial:ℝ)⁻¹*∑h:Fin (q+3),∑a:Fin (q+3),R k h a:=
    actual_bounded_orbital_class_sum W0 Slices M N Top g q x f T B hf
  have hLeft:ENNReal.ofReal (∑o:Top.Orbit g n r,(Top.coefficient o).toReal*E o)=
      ∑o:Top.Orbit g n r,Top.coefficient o*ENNReal.ofReal (E o):=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun o _=>mul_nonneg ENNReal.toReal_nonneg (hE o))]
    apply Finset.sum_congr rfl
    intro o _ho
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,hCoef]
  have hOut:ENNReal.ofReal (∑k:Fin (q+3),(k.val.factorial:ℝ)⁻¹*
        ∑h:Fin (q+3),∑a:Fin (q+3),R k h a)=
      ∑k:Fin (q+3),(k.val.factorial:ℝ≥0∞)⁻¹*
        ∑h:Fin (q+3),∑a:Fin (q+3),ENNReal.ofReal (R k h a):=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun h _=>Finset.sum_nonneg (fun a _=>hR k h a))))]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [ENNReal.ofReal_mul (by positivity),hFactor]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun h _=>Finset.sum_nonneg (fun a _=>hR k h a))]
    apply Finset.sum_congr rfl
    intro h _hh
    exact ENNReal.ofReal_sum_of_nonneg (fun a _=>hR k h a)
  refine hLeft.symm.trans ((congrArg ENNReal.ofReal he).trans (hOut.trans ?_))
  apply Finset.sum_congr rfl
  intro k _hk
  congr 1
  apply Finset.sum_congr rfl
  intro h _hh
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hb:2*h.val+a.val+k.val≤q+2
  · simp only [R,ite_eq_left hb]
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _=>Finset.sum_nonneg (fun z _=>
      Finset.sum_nonneg (fun e _=>hW k h a p z e)))]
    apply Finset.sum_congr rfl
    intro p _hp
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _=>Finset.sum_nonneg (fun e _=>hW k h a p z e))]
    apply Finset.sum_congr rfl
    intro z _hz
    exact ENNReal.ofReal_sum_of_nonneg (fun e _=>hW k h a p z e)
  · simp only [R,ite_eq_right hb,ENNReal.ofReal_zero]

end WP.V5.OrbitalBoundedClass
