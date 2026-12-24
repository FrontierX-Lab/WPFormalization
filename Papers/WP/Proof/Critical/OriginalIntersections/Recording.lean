import Papers.WP.Proof.Critical.OriginalIntersections.CutGeometry
import Papers.WP.Proof.Critical.ActualTupleCut.NativeCoreBoundaries
import Papers.WP.Proof.Critical.ShortConfigurationRecordingMultiClassification
import Papers.WP.Proof.Critical.ShortConfigurationRecordingMaskedTupleMake

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.OriginalIntersections
open Set Finset WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortBorderedLoopGeometry
open WP.External.ShortBorderedPeripheralGeometry WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry WP.Critical WP.Critical.ShortConfiguration
open scoped Classical

/-- A physical edge cap from the ACTUAL catalogue-area and perimeter bounds.
This numerical definition contains no desired recording or rate assertion. -/
def cutCap (r : ℕ) (L : ℝ) : ℕ := Nat.ceil ((r:ℝ)*L/Real.pi+3*r)
def eulerCap (r : ℕ) (L : ℝ) : ℝ := (r:ℝ)*L/Real.pi

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (X : G.Moduli g n (fun _=>0))

/-- OWN original masked-record producer. BC/BLS/PP are displayed ordinary
convex-boundary geometry suppliers, not a paper classification/count field.
No global cusped SegmentClassics or tuple companion is used. -/
theorem exists_intersecting_masked_record
    (BC : ∀{k}(o:T.Orbit g n k)(κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)c,
      PrimitiveBoundaryClassics ((Cuts.cut o X κ hκ).piece c).model ((Cuts.cut o X κ hκ).piece c).boundary)
    (BLS : ∀{k}(o:T.Orbit g n k)(κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)c,
      BorderedLoopStraighteningClassics ((Cuts.cut o X κ hκ).piece c).model ((Cuts.cut o X κ hκ).piece c).boundary)
    (PP : ∀{k}(o:T.Orbit g n k)(κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)c,
      BorderedPeripheralClassics ((Cuts.cut o X κ hκ).piece c).model ((Cuts.cut o X κ hκ).piece c).boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (γ : Fin r→H.Primitive g n X) (hi : Function.Injective γ) (hs : ∀i,H.simple (γ i))
    (L : ℝ) (hshort : ∀i,H.length (γ i)≤L)
    (hnd : ¬∀i j,i≠j→T.disjoint (γ i) (γ j))
    (hg : cutCap r L+Nat.ceil (eulerCap r L)+3≤g) :
    ∃a : CutMaskedRecordingIndex T (cutCap r L) (3*(r:ℝ)*L) X,
      MaskedTupleRecordingGeometry T (3*(r:ℝ)*L) X
        (fun {_k} o κ hκ=>Cuts.cut o X κ hκ)
        (cutCap r L) (eulerCap r L) r γ a := by
  have hlarge : eulerCap r L<((A.model g n X).negativeEuler:ℝ) :=
    euler_lt_of_large_genus A X _ (by omega)
  obtain ⟨k,hkpos,hkcap,κ,o,hκ,hlen,hselected⟩:=
    ActualTupleCut.exists_original_tuple_selected_cut A T AC X γ hi hs L hshort hnd hlarge
  obtain ⟨select,_hne,hcard,hEuler,hcoords,hwitness⟩:=
    hselected (Cuts.cut o X κ hκ) (Cuts.region o X κ hκ) (Cuts.boundary o X κ hκ)
  have hclass:=actual_selected_simple_component_bad_or_marked (Cuts.cut o X κ hκ)
    (Cuts.region o X κ hκ) (AC.complete_domain g n X) (Cuts.twoCusp o X κ hκ)
    J PC (BC o κ hκ) (BLS o κ hκ) (PP o κ hκ)
    (actualAmbientTuple A X γ) (actualAmbientTuple_simple A AC X γ hs) select
    (actual_intersecting_tuple_nonisolated A AC X γ hi hnd)
    (eulerCap r L) (by change k≤cutCap r L at hkcap;omega)
    hEuler hwitness
  have hbox : (fun e=>H.length (κ e))∈cutLengthBox k (3*(r:ℝ)*L) := by
    exact ⟨fun e=>(H.length_pos (κ e)).le,fun e=>
      (Finset.single_le_sum (fun i _=>(H.length_pos (κ i)).le) (Finset.mem_univ e)).trans hlen⟩
  obtain ⟨a,hao,hak⟩:=exists_actualCutWindow T (3*(r:ℝ)*L) X o κ hκ hkpos hbox hclass
  subst o
  subst κ
  refine ⟨⟨⟨⟨k,by change k≤cutCap r L at hkcap;omega⟩,hkpos⟩,
    makeMaskedWindow T (3*(r:ℝ)*L) X a (supportingSelectedSet select)⟩,?_⟩
  exact MaskedTupleRecordingGeometry_makeMaskedWindow T (3*(r:ℝ)*L) X
    (fun {_k} o κ hκ=>Cuts.cut o X κ hκ) a (supportingSelectedSet select)
    (cutCap r L) hkcap hkpos (eulerCap r L) r γ hcard hEuler hcoords

end WP.V5.Stage1.OriginalIntersections
