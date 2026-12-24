import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Area
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.OpenRange

/-! The canonical orbit map is globally injective on the original graft.
The dense true triangle interiors distinguish even the seam points. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot DecorationPath CanonicalGraftAtlas OpeningHead
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private def graftInteriorPoints (g : GraftedData) (G : GraftMetricRegularity g) :
    Set (GraftedSurface g G) :=
  ⋃ v : GraftVertex g, graftPiece g G v '' {z : Triangle | z.val ∈ developedTriangleInterior}

private theorem dense_graftInteriorPoints (g : GraftedData) (G : GraftMetricRegularity g) :
    Dense (graftInteriorPoints g G) := by
  let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
  intro x
  obtain ⟨⟨v,q⟩,rfl⟩ := SeparationQuotient.surjective_mk x
  change graftPiece g G v q ∈ closure (graftInteriorPoints g G)
  apply _root_.mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp
    (hU.preimage (piece_lipschitz g G v).continuous) q hxU
  obtain ⟨w,hwB,hwI⟩ := _root_.mem_closure_iff.mp (triangleRegion_subset_closure_developedInterior q.property)
    (ball q.val r) isOpen_ball (mem_ball_self hr)
  let w' : Triangle := ⟨w,developedTriangleInterior_subset hwI⟩
  have hw' : w' ∈ ball q r := hwB
  exact ⟨graftPiece g G v w',hBall hw',mem_iUnion.mpr ⟨v,w',hwI,rfl⟩⟩

private theorem graftOrbitMap_injOn_interiors (g : GraftedData) (G : GraftMetricRegularity g) :
    InjOn (graftOrbitMap g G) (graftInteriorPoints g G) := by
  classical
  intro x hx y hy he
  obtain ⟨v,z,hz,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨w,q,hq,rfl⟩ := mem_iUnion.mp hy
  rw [graftOrbitMap_piece,graftOrbitMap_piece] at he
  let D := canonicalGraftAtlas g
  let a := D.chart v • z.val
  let b := D.chart w • q.val
  have ha : a ∈ graftTriangleInterior g v := ⟨z.val,hz,rfl⟩
  have hb : b ∈ graftTriangleInterior g w := ⟨q.val,hq,rfl⟩
  by_cases hs : v = w
  · subst w
    have hab := graftOrbitProjection_injOn_triangle g v ha hb he
    have hqz : z = q := Subtype.ext (MulAction.injective (D.chart v) hab)
    rw [hqz]
  · exact (disjoint_left.mp (pairwise_graftOrbitTile g hs)
      ⟨a,ha,rfl⟩ ⟨b,hb,he.symm⟩).elim

private theorem isOpen_graftOrbitMap_image_inter_interior (g : GraftedData)
    (G : GraftMetricRegularity g) {S : Set (GraftedSurface g G)} (hS : IsOpen S) :
    IsOpen (graftOrbitMap g G '' (S ∩ graftInteriorPoints g G)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v,q,hq,rfl⟩ := mem_iUnion.mp hx.2
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp
    (hS.preimage (piece_lipschitz g G v).continuous) q hx.1
  let W := developedTriangleInterior ∩ ball q.val r
  let A := (canonicalGraftAtlas g).chart v
  let Q := projection (canonicalGraftGroup g)
  have hW : IsOpen W := isOpen_developedTriangleInterior.inter isOpen_ball
  have hLift : IsOpen ((fun z : ℍ => A • z) '' W) := (Homeomorph.smul A).isOpenMap _ hW
  have hImage : IsOpen (Q '' (fun z : ℍ => A • z) '' W) :=
    (isOpenQuotientMap_projection _).isOpenMap _ hLift
  rw [graftOrbitMap_piece]
  have hqW : q.val ∈ W := ⟨hq,mem_ball_self hr⟩
  apply Filter.mem_of_superset (hImage.mem_nhds
    (mem_image_of_mem _ (mem_image_of_mem _ hqW)))
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  let w : Triangle := ⟨z,developedTriangleInterior_subset hz.1⟩
  have hw : w ∈ ball q r := hz.2
  exact ⟨graftPiece g G v w,⟨hBall hw,mem_iUnion.mpr ⟨v,w,hz.1,rfl⟩⟩,
    graftOrbitMap_piece g G v w⟩

/-- The exact graft projection identifies no distinct points of the
original zero-chain-distance quotient. -/
theorem graftOrbitMap_injective (g : GraftedData) (G : GraftMetricRegularity g) :
    Function.Injective (graftOrbitMap g G) := by
  intro x y he
  by_contra hne
  obtain ⟨U,V,hU,hV,hx,hy,hUV⟩ := t2_separation hne
  let f := graftOrbitMap g G
  let D := graftInteriorPoints g G
  have hF := continuous_graftOrbitMap g G
  have hD := dense_graftInteriorPoints g G
  have hOpen := isOpenMap_graftOrbitMap g G
  have hU' : IsOpen (U ∩ f ⁻¹' (f '' V)) := hU.inter ((hOpen V hV).preimage hF)
  have hMem : x ∈ U ∩ f ⁻¹' (f '' V) := ⟨hx,y,hy,he.symm⟩
  obtain ⟨x',hx'D,hx'U⟩ := hD.exists_mem_open hU' ⟨x,hMem⟩
  have hA : IsOpen (f '' (U ∩ D)) := isOpen_graftOrbitMap_image_inter_interior g G hU
  have hV' : IsOpen (V ∩ f ⁻¹' (f '' (U ∩ D))) := hV.inter (hA.preimage hF)
  obtain ⟨y',hy'V,hy'⟩ := hx'U.2
  have hy'Mem : y' ∈ V ∩ f ⁻¹' (f '' (U ∩ D)) :=
    ⟨hy'V,x',⟨hx'U.1,hx'D⟩,hy'.symm⟩
  obtain ⟨y'',hy''D,hy''V⟩ := hD.exists_mem_open hV' ⟨y',hy'Mem⟩
  obtain ⟨x'',hx'',he⟩ := hy''V.2
  have hEq := graftOrbitMap_injOn_interiors g G hx''.2 hy''D he
  exact disjoint_left.mp hUV hx''.1 (hEq.symm ▸ hy''V.1)

end WP.V5.Brownian.BC.GraftDeterministic
