import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.OrderedDipole
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.AllocationWeight
import Papers.WP.Proof.Critical.CutBoundedComponentRealization

noncomputable section
set_option autoImplicit false
universe u v w z
open Set
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.External.ShortFillingGeometry WP.External.HyperbolicPacking
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

def orbitSideComplexity {g n r : ℕ} (hr : 0 < r) (o : TwoSideOrbit T g n r)
    (b : Fin 2) : ℕ :=
  complexity ((orderedOrbitRealization T hr o).genus b)
    (cutCuspHistogram (orderedOrbitRealization T hr o).cusps b+r)

lemma orbit_side_complexity_actual {g n r : ℕ} (hr : 0 < r)
    (o : TwoSideOrbit T g n r) (b : Fin 2) :
    orbitSideComplexity T hr o b = complexity
      ((T.cut o.val).genus ((orderedOrbitRealization T hr o).vertices.symm b))
      ((T.cut o.val).boundaryCount ((orderedOrbitRealization T hr o).vertices.symm b)) := by
  let R:=orderedOrbitRealization T hr o
  have hg:=R.isomorphism.genus_eq (R.vertices.symm b)
  have hb:=R.isomorphism.boundaryCount_eq (R.vertices.symm b)
  change R.genus (R.vertices (R.vertices.symm b))=_ at hg
  change _=((dipoleSkeleton r).cutData R.genus R.cusps).boundaryCount
    (R.vertices (R.vertices.symm b)) at hb
  rw [R.vertices.apply_symm_apply] at hg hb
  rw [dipole_boundaryCount] at hb
  change complexity (R.genus b) (cutCuspHistogram R.cusps b+r)=_
  rw [hg,←hb]

lemma orbit_side_complexity_pos {g n r : ℕ} (hr : 0 < r)
    (o : TwoSideOrbit T g n r) (b : Fin 2) : 0 < orbitSideComplexity T hr o b := by
  rw [orbit_side_complexity_actual]
  have hs:=T.cut_stable o.val ((orderedOrbitRealization T hr o).vertices.symm b)
  unfold Stable complexity at *
  omega

lemma orbit_side_complexity_sum {g n r : ℕ} (hr : 0 < r)
    (o : TwoSideOrbit T g n r) :
    orbitSideComplexity T hr o 0+orbitSideComplexity T hr o 1=complexity g n := by
  have he:=CutGraphData.sum_complexity (T.cut o.val) (T.cut_stable o.val) (T.cut_euler o.val)
  have hs:=Equiv.sum_comp (orderedOrbitRealization T hr o).vertices.symm
    (fun c=>complexity ((T.cut o.val).genus c) ((T.cut o.val).boundaryCount c))
  simp_rw [orbit_side_complexity_actual]
  rw [Fin.sum_univ_two] at hs
  exact hs.trans he

/-- Gauss--Bonnet on the original intrinsic cut pieces, with both labelled
cusp fibres and actual edge-side boundary fibres retained. -/
lemma original_side_area {A : AmbientRealization H} {g n r : ℕ} (hr : 0 < r)
    (o : TwoSideOrbit T g n r) {X : G.Moduli g n (fun _=>0)}
    {f : Fin r→H.Primitive g n X} {hf : T.orbitMem o.val X f}
    (C : CutComponentRealization A T o.val X f hf) (b : Fin 2) :
    ((C.piece ((orderedOrbitRealization T hr o).vertices.symm b)).model.surface.area univ).toReal =
      2*Real.pi*(orbitSideComplexity T hr o b:ℝ) := by
  rw [(C.piece _).model.gauss_bonnet,ENNReal.toReal_ofReal (by positivity),
    ShortConfiguration.cutComponent_negativeEuler_eq_complexity C,
    ←orbit_side_complexity_actual]

end WP.V5.CompetingCuts
