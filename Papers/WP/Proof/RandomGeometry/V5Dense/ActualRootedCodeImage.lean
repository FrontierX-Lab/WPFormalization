import Papers.WP.Proof.RandomGeometry.V5Dense.ActualRootedCutCode
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeStar
import Papers.WP.Proof.RandomGeometry.GeneralPlanarRemainderIntegration

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.DenseAllrCutCode
open WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut Finset MeasureTheory Set
open scoped ENNReal
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} {k : Fin r→ ℕ}

def actualCodeImage (hg : 1≤ g) : Finset (RootedCutCode n r) := by
  classical
  exact Finset.univ.image (actualRootedCode T (n:=n) (r:=r) (k:=k) hg)

theorem mem_actualCodeImage (hg : 1≤ g) (q : RootedCutCode n r) :
    q∈actualCodeImage T (k:=k) hg ↔ ∃o : GeneralPlanarOrbit T g n r k,actualRootedCode T hg o=q := by
  classical
  simp only [actualCodeImage,Finset.mem_image,Finset.mem_univ,true_and]

/-- Every code in the complete image retains actual component stability. -/
theorem actualCodeImage_stable (hg : 1≤ g) (q : RootedCutCode n r)
    (hq : q∈actualCodeImage T (k:=k) hg) :
    ∀c,Stable ((codedCut g n r q).genus c) ((codedCut g n r q).boundaryCount c) := by
  obtain ⟨o,rfl⟩ := (mem_actualCodeImage T hg q).mp hq
  exact (actualRootedCodeIso T hg o).symm.stable (T.cut_stable o.val)

/-- Ordered enclosed cusp counts are transported exactly, not replaced by
local vertex counts. -/
theorem actualCodeImage_planar_sides (hg : 1≤ g) (q : RootedCutCode n r)
    (hq : q∈actualCodeImage T (k:=k) hg) :
    ∀e,∃S,(codedCut g n r q).PlanarSide e S ∧ S.card=k e := by
  obtain ⟨o,rfl⟩ := (mem_actualCodeImage T hg q).mp hq
  intro e
  obtain ⟨S,hS,hcard⟩ := o.property e
  exact ⟨S,((actualRootedCodeIso T hg o).planarSide e S).mpr hS,hcard⟩

theorem actualCodeImage_connected (hg : 1≤ g) (q : RootedCutCode n r)
    (hq : q∈actualCodeImage T (k:=k) hg) :
    (codedCut g n r q).ConnectedWithin Finset.univ := by
  classical
  obtain ⟨o,rfl⟩ := (mem_actualCodeImage T hg q).mp hq
  have h := (actualRootedCodeIso T hg o).symm.connectedWithin Finset.univ (T.cut_connected o.val)
  have he : (actualRootedCodeIso T hg o).symm.vertices Finset.univ=Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro c
    exact Finset.mem_map.mpr ⟨(actualRootedCodeIso T hg o).symm.vertexEquiv.symm c,Finset.mem_univ _,(actualRootedCodeIso T hg o).symm.vertexEquiv.apply_symm_apply c⟩
  rw [he] at h
  exact h

/-- The finite incidence shape is a genuine tree, proved from the same actual
side witnesses rather than added as a shape/law field. -/
theorem actualCodeImage_isTree (hg : 1≤ g) (q : RootedCutCode n r)
    (hq : q∈actualCodeImage T (k:=k) hg) : (graph (codedCut g n r q)).IsTree := by
  apply graph_isTree _ (actualCodeImage_connected T hg q hq)
  intro e
  obtain ⟨S,⟨U,hside,_,_⟩,_⟩ := actualCodeImage_planar_sides T hg q hq e
  exact ⟨U,hside⟩

/-- Exact finite sum over the actual code image. No divisor, orientation
normalization or independence assertion is introduced. -/
theorem actual_code_image_sum (hg : 1≤ g) (F : RootedCutCode n r→ ℝ≥0∞) :
    ∑q∈actualCodeImage T (k:=k) hg,F q=
      ∑o : GeneralPlanarOrbit T g n r k,F (actualRootedCode T hg o) := by
  classical
  unfold actualCodeImage
  exact Finset.sum_image (actualRootedCode_injective T hg).injOn

/-- The number of candidate incidence shapes depends only on r, even though
the exact actual cusp assignments still depend on n and all enclosed k. -/
def actualShapeImage (hg : 1≤ g) : Finset (RootedCutShape r) := by
  classical
  exact (actualCodeImage T (n:=n) (r:=r) (k:=k) hg).image Prod.fst

theorem actual_shapes_card_uniform (hg : 1≤ g) :
    (actualShapeImage T (n:=n) (r:=r) (k:=k) hg).card≤(r+1)^(2*r) := by
  classical
  simpa only [actualShapeImage,rootedCutShape_card] using Finset.card_le_univ
    ((actualCodeImage T (n:=n) (r:=r) (k:=k) hg).image Prod.fst)

/-- SAME actual physical component volume product on the nonnegative orthant. -/
theorem actual_code_volumeProduct (hg : 1≤ g) (o : GeneralPlanarOrbit T g n r k)
    (x : Fin r→ ℝ) (hx : ∀e,0≤ x e) :
    (codedCut g n r (actualRootedCode T hg o)).volumeProduct G x=(T.cut o.val).volumeProduct G x :=
  (actualRootedCodeIso T hg o).volumeProduct_eq G x hx
    ((actualRootedCodeIso T hg o).symm.stable (T.cut_stable o.val))

/-- Literal cut integral associated with code data, on the original physical
length coordinates with each original twist factor exactly once. -/
def codedOrthantIntegral (g n r : ℕ) (q : RootedCutCode n r)
    (F : (Fin r→ ℝ)→ ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻x : Fin r→ ℝ in {x | ∀e,0≤ x e},F x*ENNReal.ofReal ((codedCut g n r q).volumeProduct G x)*∏e,ENNReal.ofReal (x e)

variable (MI : MirzakhaniIntegration G H T)
include MI in
/-- Complete original all-r planar-orbit MI bound as an exact finite sum of
actual rooted-cut codes, retaining all nonstars. Only coefficients<=1 are used. -/
theorem actual_allr_planar_code_integral_upper (hg : 2≤ g) (hn : 1≤ n)
    (F : (Fin r→ ℝ)→ ℝ≥0∞) (hF : Measurable F) :
    (∫⁻X : G.Moduli g n (fun _=>0),∑'o : GeneralPlanarOrbit T g n r k,T.orbitSum o.val F X ∂G.wpMeasure g n (fun _=>0))≤
      ∑q∈actualCodeImage T (k:=k) (by omega : 1≤ g),codedOrthantIntegral (G:=G) g n r q F := by
  have h1 : 1≤ g := by omega
  rw [actual_code_image_sum T h1,lintegral_tsum (fun o : GeneralPlanarOrbit T g n r k=>(MI.orbitSum_measurable o.val F hF).aemeasurable),tsum_fintype]
  apply Finset.sum_le_sum
  intro o _
  rw [MI.orbit_integral o.val (by unfold Stable;omega)
    (by intro h;have hh:=congrArg Prod.fst h;norm_num at hh;omega)
    (by intro h;have hh:=congrArg Prod.snd h;norm_num at hh;omega) F hF]
  have he : (∫⁻x : Fin r→ ℝ in {x | ∀e,0≤ x e},F x*ENNReal.ofReal ((T.cut o.val).volumeProduct G x)*∏e,ENNReal.ofReal (x e))=
      codedOrthantIntegral (G:=G) g n r (actualRootedCode T h1 o) F := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (pants_orthant_measurable r)] with x hx
    rw [actual_code_volumeProduct T h1 o x hx]
  rw [he]
  exact mul_le_of_le_one_left' (multicurve_coefficient_le_one T o.val)

variable (C : CollarGeometry G H T)
include C MI in
/-- The upper bound is also on the complete ORIGINAL actual short curve-tuple
count, not only an abstract orbit sum. The shortness premise is the usual
collar regime ensuring the original curves are mutually disjoint. -/
theorem actual_allr_native_window_integral_upper (hg : 2≤ g) (hn : 1≤ n)
    (L : ℝ) (hL : L<2*Real.arsinh 1) (I : Fin r→ Set ℝ)
    (hI : ∀i,MeasurableSet (I i)) (hsub : ∀i,I i⊆Set.Icc 0 L) :
    (∫⁻X : G.Moduli g n (fun _=>0),(generalPlanarWindowCount H X k L I : ℝ≥0∞) ∂G.wpMeasure g n (fun _=>0))≤
      ∑q∈actualCodeImage T (k:=k) (by omega : 1≤ g),codedOrthantIntegral (G:=G) g n r q (pantsWindowTest I) := by
  have he : (fun X : G.Moduli g n (fun _=>0)=>(generalPlanarWindowCount H X k L I : ℝ≥0∞))=
      fun X=>∑'o : GeneralPlanarOrbit T g n r k,T.orbitSum o.val (pantsWindowTest I) X := by
    funext X
    exact ((generalPlanar_weighted_orbit_sum T C (by omega : 1≤ g) X k L hL _ (pantsWindowTest_support I L hsub)).trans
      (generalPlanarTupleWindowSum_test_eq_count H X k L I)).symm
  rw [he]
  exact actual_allr_planar_code_integral_upper T MI hg hn _ (pantsWindowTest_measurable I hI)

#print axioms actual_allr_native_window_integral_upper
#print axioms actualCodeImage
#print axioms mem_actualCodeImage
#print axioms actualCodeImage_stable
#print axioms actualCodeImage_planar_sides
#print axioms actualCodeImage_connected
#print axioms actualCodeImage_isTree
#print axioms actual_code_image_sum
#print axioms actualShapeImage
#print axioms actual_shapes_card_uniform
#print axioms actual_code_volumeProduct
#print axioms codedOrthantIntegral
#print axioms actual_allr_planar_code_integral_upper
end WP.V5.DenseAllrCutCode
