import Papers.WP.Proof.Local.CutPairInterior.Membership

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CutPairInterior
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.Local.ConformalWitness.ActualCrossing

variable (Delta : Subgroup SL(2,ℝ)) [IsCancelSMul Delta ℍ]

/-- The SAME original periodic curve on the actual CLOSED core carrier.
The domain is the genuine imageDomain, not the full complete quotient. -/
def originalCoreLoop (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis⊆cutComponent Delta F z) :
    ClosedLoop (Space (pieceGroup Delta F z) (pieceDomain Delta F z)) where
  map := ⟨fun t=>⟨(FreeLoops.primitiveLoop (pieceGroup Delta F z)
      (originalInteriorAxis Delta F z u hu)).map t,
    ⟨u.axis ((t:ℝ)*u.period),subset_closure (hu (mem_range_self _)),rfl⟩⟩,
    (FreeLoops.primitiveLoop (pieceGroup Delta F z)
      (originalInteriorAxis Delta F z u hu)).map.continuous.subtype_mk _⟩
  closed := Subtype.ext (FreeLoops.primitiveLoop (pieceGroup Delta F z)
    (originalInteriorAxis Delta F z u hu)).closed

/-- All points and the complete periodic parameter are unchanged. -/
theorem originalCoreLoop_val (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis⊆cutComponent Delta F z) (t : unitInterval) :
    ((originalCoreLoop Delta F z u hu).map t).val=
      (FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z u hu)).map t := rfl

theorem originalCoreLoop_trace (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis⊆cutComponent Delta F z) :
    (originalCoreLoop Delta F z u hu).trace=
      (Subtype.val : Space (pieceGroup Delta F z) (pieceDomain Delta F z) →
        OrbitSurface (pieceGroup Delta F z)) ⁻¹'
      (FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z u hu)).trace := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact mem_range_self t
  · rintro ⟨t,ht⟩
    exact ⟨t,Subtype.ext ht⟩

theorem originalCoreLoop_simple (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis⊆cutComponent Delta F z)
    (hs : (FreeLoops.primitiveLoop Delta u).Simple) : (originalCoreLoop Delta F z u hu).Simple := by
  intro s hs' t ht he
  exact originalInteriorLoop_simple Delta F z u hu hs hs' ht (congrArg Subtype.val he)

variable [DiscreteTopology Delta]

/-- Every original parameter avoids the ACTUAL physical boundary of the
closed core. No absence of self-paired ambient cuff germs is assumed. -/
theorem originalCoreLoop_avoids_boundary
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis⊆cutComponent Delta F z) (t : unitInterval) :
    (originalCoreLoop Delta F z u hu).map t∉
      boundary (pieceGroup Delta F z) (pieceDomain Delta F z) := by
  have hi:=originalInteriorLoop_trace_subset Delta F z u hu (mem_range_self t)
  rw [componentOrbitImage_eq_domain_interior Delta F z hz] at hi
  exact fun hb=>hb.2 hi

/-- Restriction to the genuine closed core preserves a crossing in its
ACTUAL open interior. This proves the needed local chart rather than using
a homeomorphism as a global metric isometry. -/
theorem crossAt_closed_core_of_interior
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (A B : Set (OrbitSurface (pieceGroup Delta F z)))
    (hA : A⊆componentOrbitImage Delta F z) (hB : B⊆componentOrbitImage Delta F z)
    (p : Space (pieceGroup Delta F z) (pieceDomain Delta F z))
    (hp : p.val∈componentOrbitImage Delta F z) (hcross : CrossAt A B p.val) :
    CrossAt (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) p := by
  let U:=componentOrbitImage Delta F z
  let i : U → OrbitSurface (pieceGroup Delta F z):=Subtype.val
  have hUC : U⊆imageDomain (pieceGroup Delta F z) (pieceDomain Delta F z):=image_mono subset_closure
  let j : U → Space (pieceGroup Delta F z) (pieceDomain Delta F z):=fun x=>⟨x.val,hUC x.property⟩
  have hjc : Continuous j:=continuous_subtype_val.subtype_mk _
  have hje : IsEmbedding j:=IsEmbedding.of_comp hjc continuous_subtype_val
    (show IsEmbedding ((Subtype.val : Space (pieceGroup Delta F z) (pieceDomain Delta F z) →
      OrbitSurface (pieceGroup Delta F z)) ∘ j) from IsEmbedding.subtypeVal)
  have hjr : range j=(Subtype.val : Space (pieceGroup Delta F z) (pieceDomain Delta F z) →
      OrbitSurface (pieceGroup Delta F z)) ⁻¹' U:=by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  have hjo : IsOpenEmbedding j:=⟨hje,hjr ▸ (componentOrbitImage_open Delta F z).preimage continuous_subtype_val⟩
  have hio : IsOpenEmbedding i:=(componentOrbitImage_open Delta F z).isOpenEmbedding_subtypeVal
  let q : U:=⟨p.val,hp⟩
  have hi:=crossAt_preimage_openEmbedding i hio A B q hcross
  have hj:=crossAt_openEmbedding j hjo _ _ q hi
  have himage (C : Set (OrbitSurface (pieceGroup Delta F z))) (hC : C⊆U) :
      j '' (i ⁻¹' C)=(Subtype.val : Space (pieceGroup Delta F z) (pieceDomain Delta F z) →
        OrbitSurface (pieceGroup Delta F z)) ⁻¹' C:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x.val,hC hx⟩,hx,Subtype.ext rfl⟩
  simpa only [himage A hA,himage B hB] using hj

/-- The original once-crossing pair is present in the ACTUAL CLOSED core,
with every point and period retained, not just in its full complete cover. -/
theorem originalCoreLoop_singleCrossing
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u v : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis⊆cutComponent Delta F z) (hv : range v.axis⊆cutComponent Delta F z)
    (h : SingleCrossing (FreeLoops.primitiveLoop Delta u) (FreeLoops.primitiveLoop Delta v)) :
    SingleCrossing (originalCoreLoop Delta F z u hu) (originalCoreLoop Delta F z v hv) := by
  have hfull:=originalInteriorLoop_singleCrossing Delta F z u v hu hv h
  obtain ⟨p,hint,hcross⟩:=hfull
  have hpin:=hint.symm.subset (mem_singleton p)
  have hpU:=originalInteriorLoop_trace_subset Delta F z u hu hpin.1
  have hpC : p∈imageDomain (pieceGroup Delta F z) (pieceDomain Delta F z):=
    (image_mono subset_closure) hpU
  let q : Space (pieceGroup Delta F z) (pieceDomain Delta F z):=⟨p,hpC⟩
  refine ⟨q,?_,?_⟩
  · rw [originalCoreLoop_trace,originalCoreLoop_trace,←preimage_inter,hint]
    ext x
    exact ⟨fun hx=>Subtype.ext hx,fun hx=>congrArg Subtype.val hx⟩
  · rw [originalCoreLoop_trace,originalCoreLoop_trace]
    exact crossAt_closed_core_of_interior Delta F z _ _
      (originalInteriorLoop_trace_subset Delta F z u hu)
      (originalInteriorLoop_trace_subset Delta F z v hv) q hpU hcross

end WP.V5.Local.CutPairInterior
