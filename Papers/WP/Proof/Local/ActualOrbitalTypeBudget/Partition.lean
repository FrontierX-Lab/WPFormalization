import Papers.WP.Proof.Local.ActualOrbitalTypeBudget.Budget
import Papers.WP.Proof.Local.SourceRootTypes.Values

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalTypeBudget
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.CutSupport WP.V5.RootType

/-- The actual signed AH weights, not a given supported family, have the
source's exact legitimate-root truncation. ALL possible star roots remain
until their true intrinsic support is used. -/
theorem actual_root_sum_eq_legitimate
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) :
    (∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c),
      D.volumeProduct G x.val*rootAverage M D st c x f T)=
    ∑c:Fin D.components,if legitimateRoot D ⌊2*T/Real.pi⌋₊ c then
      D.volumeProduct G x.val*rootAverage M D st c x f T else 0:=by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _hc
  by_cases hs:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c
  · by_cases hb:2*D.genus c+D.boundaryCount c≤⌊2*T/Real.pi⌋₊+2
    · exact (ite_eq_left hs).trans (ite_eq_left ⟨hs,hb⟩).symm
    · have hz:=rootAverage_zero_of_complexity W0 Slices M N D st c x f T B hf (by omega)
      rw [ite_eq_left hs,hz,mul_zero,ite_eq_right (fun h:legitimateRoot D ⌊2*T/Real.pi⌋₊ c=>hb h.2)]
  · rw [ite_eq_right hs,ite_eq_right (fun h:legitimateRoot D ⌊2*T/Real.pi⌋₊ c=>hs h.1)]

/-- FULL original bounded k/h/a and ALL matching source indices are derived
for the actual AH weights from the intrinsic support and exact finite
matching partition. The original threshold and all n, including zero, stay. -/
theorem actual_root_type_expanded_value
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (g:ℕ) (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B)
    (hLarge:2*T/Real.pi+2<(g:ℝ)) :
    (∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c),
      D.volumeProduct G x.val*rootAverage M D st c x f T)=
      rootTypeExpandedValue D g hEuler st ⌊2*T/Real.pi⌋₊
        (fun c=>D.volumeProduct G x.val*rootAverage M D st c x f T) :=by
  have hp:0≤2*T/Real.pi:=div_nonneg (mul_nonneg (by norm_num) hf.1) Real.pi_pos.le
  have hl:((⌊2*T/Real.pi⌋₊+2:ℕ):ℝ)<(g:ℝ):=by
    have hfloor:=Nat.floor_le hp
    push_cast
    linarith
  have hn:⌊2*T/Real.pi⌋₊+2<g:=by exact_mod_cast hl
  exact (actual_root_sum_eq_legitimate W0 Slices M N D st x f T B hf).trans
    (rootTypeExpandedValue_eq D g hConnected hEuler st ⌊2*T/Real.pi⌋₊ hn
      (fun c=>D.volumeProduct G x.val*rootAverage M D st c x f T)).symm

end WP.V5.OrbitalTypeBudget
