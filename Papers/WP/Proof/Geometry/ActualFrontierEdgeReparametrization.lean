import Papers.WP.Proof.Topology.RationalNativeGraphSignedPushforward
import Papers.WP.Proof.Geometry.ActualCompactConvexFrontierGraph
import Papers.WP.Proof.Geometry.CompactConvexBoundaryIncidence

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)

abbrev NativeFaceSpace (e : TrueFace f) :=
  {z : fundamentalDomain Γ C o // klein z ∈ e.val}

/-- The whole true closed face has its original native interval parameter. -/
def nativeFaceParameter (e : TrueFace f) : I ≃ₜ NativeFaceSpace Γ C o f e := by
  let g : I → NativeFaceSpace Γ C o f e := fun t =>
    ⟨nativeFaceArc Γ C o f hcompact hmodel e t,
      nativeFaceArc_mem Γ C o f hcompact hmodel e t⟩
  have hi : Function.Injective g := fun _ _ h =>
    nativeFaceArc_injective Γ C o f hcompact hmodel e (congrArg Subtype.val h)
  have hs : Function.Surjective g := by
    intro z
    have hz : z.val ∈ range (nativeFaceArc Γ C o f hcompact hmodel e) :=
      (nativeFaceArc_range Γ C o f hcompact hmodel e).symm ▸ z.property
    obtain ⟨t, ht⟩ := hz
    exact ⟨t, Subtype.ext ht⟩
  have hc : Continuous g :=
    (nativeFaceArc_continuous Γ C o f hcompact hmodel e).subtype_mk _
  exact (Equiv.ofBijective g ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap

@[simp] lemma nativeFaceParameter_value (e : TrueFace f) (t : I) :
    (nativeFaceParameter Γ C o f hcompact hmodel e t).val =
      nativeFaceArc Γ C o f hcompact hmodel e t := rfl

variable [IsCancelSMul Γ ℍ]
variable (hInv : Invariant Γ C)

/-- A fixed deck lift meeting two open faces maps their complete closed faces. -/
def deckFaceHomeomorph (e d : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (γ : Γ)
    (hw : klein (γ • z) ∈ faceOpen f hcompact d) :
    NativeFaceSpace Γ C o f e ≃ₜ NativeFaceSpace Γ C o f d := by
  have hforward := true_face_translate_subset Γ C o hInv f hcompact hmodel e d z hz γ hw
  have hback := true_face_translate_subset Γ C o hInv f hcompact hmodel d e
    (γ • z) hw γ⁻¹ (by simpa only [inv_smul_smul] using hz)
  have hK (j : TrueFace f) (x : ℍ) (hx : klein x ∈ j.val) :
      x ∈ fundamentalDomain Γ C o := by
    have h := (face_isExtreme f j).1 hx
    rw [← hmodel] at h
    exact klein_injective.mem_set_image.mp h
  refine
    { toFun := fun x => ⟨⟨γ • x.val.val, hK d _ (hforward _ x.property)⟩,
        hforward _ x.property⟩
      invFun := fun y => ⟨⟨γ⁻¹ • y.val.val, hK e _ (hback _ y.property)⟩,
        hback _ y.property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact inv_smul_smul γ x.val.val
  · intro y
    apply Subtype.ext
    apply Subtype.ext
    exact smul_inv_smul γ y.val.val
  · exact ((((OrbitSurface.isometry_action Γ γ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _)
  · exact ((((OrbitSurface.isometry_action Γ γ⁻¹).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _)

omit [IsCancelSMul Γ ℍ] in
@[simp] lemma deckFaceHomeomorph_value (e d : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (γ : Γ)
    (hw : klein (γ • z) ∈ faceOpen f hcompact d) (x : NativeFaceSpace Γ C o f e) :
    (deckFaceHomeomorph Γ C o f hcompact hmodel hInv e d z hz γ hw x).val.val =
      γ • x.val.val := rfl

/-- Genuine interval reparametrization: no affine parameter law is asserted. -/
def deckFaceParameter (e d : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (γ : Γ)
    (hw : klein (γ • z) ∈ faceOpen f hcompact d) : I ≃ₜ I :=
  (nativeFaceParameter Γ C o f hcompact hmodel e).trans
    ((deckFaceHomeomorph Γ C o f hcompact hmodel hInv e d z hz γ hw).trans
      (nativeFaceParameter Γ C o f hcompact hmodel d).symm)

omit [IsCancelSMul Γ ℍ] in
lemma deckFaceParameter_arc (e d : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (γ : Γ)
    (hw : klein (γ • z) ∈ faceOpen f hcompact d) (t : I) :
    (nativeFaceArc Γ C o f hcompact hmodel d
      (deckFaceParameter Γ C o f hcompact hmodel hInv e d z hz γ hw t)).val =
      γ • (nativeFaceArc Γ C o f hcompact hmodel e t).val := by
  have he := (nativeFaceParameter Γ C o f hcompact hmodel d).apply_symm_apply
    (deckFaceHomeomorph Γ C o f hcompact hmodel hInv e d z hz γ hw
      (nativeFaceParameter Γ C o f hcompact hmodel e t))
  exact congrArg (fun x : NativeFaceSpace Γ C o f d => x.val.val) he

omit [IsCancelSMul Γ ℍ] in
lemma deckFaceParameter_projection (e d : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (γ : Γ)
    (hw : klein (γ • z) ∈ faceOpen f hcompact d) (t : I) :
    fundamentalProjection Γ C o (nativeFaceArc Γ C o f hcompact hmodel d
      (deckFaceParameter Γ C o f hcompact hmodel hInv e d z hz γ hw t)) =
      fundamentalProjection Γ C o (nativeFaceArc Γ C o f hcompact hmodel e t) := by
  apply Subtype.ext
  change OrbitSurface.projection Γ _ = OrbitSurface.projection Γ _
  rw [deckFaceParameter_arc Γ C o f hcompact hmodel hInv e d z hz γ hw]
  exact OrbitSurface.projection_smul Γ γ _

variable (hc : IsClosed C)

include hInv hc in
/-- The original qK on each true face has a genuine interval reparametrization
into the original selected projected representative. -/
theorem exists_projectedFaceParameter (e : TrueFace f) :
    ∃ φ : I ≃ₜ I, ∀ t : I,
      actualNativeArc Γ C o f hcompact hmodel (trueFaceProjectionIndex Γ C o f e) (φ t) =
        fundamentalProjection Γ C o (nativeFaceArc Γ C o f hcompact hmodel e t) := by
  let j := trueFaceProjectionIndex Γ C o f e
  let d := projectedFaceRep Γ C o f j
  let t₀ : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let z := nativeFaceArc Γ C o f hcompact hmodel e t₀
  have hz : klein z ∈ faceOpen f hcompact e :=
    nativeFaceArc_open Γ C o f hcompact hmodel e t₀ (by constructor <;> norm_num [t₀])
  have hd : projectedFace Γ C o f d = projectedFace Γ C o f e :=
    projectedFaceRep_spec Γ C o f j
  obtain ⟨w, ⟨hp, hw⟩, _⟩ := projected_face_unique_preimage Γ C o hInv hc
    f hcompact hmodel e d z hz hd
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp
    (congrArg Subtype.val hp.symm)
  have hwd : klein (γ • z.val) ∈ faceOpen f hcompact d := by
    simpa only [hγ] using hw
  refine ⟨deckFaceParameter Γ C o f hcompact hmodel hInv e d z hz γ hwd, ?_⟩
  intro t
  exact deckFaceParameter_projection Γ C o f hcompact hmodel hInv e d z hz γ hwd t

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Topology.RationalNativeGraph

/-- The endpoint labels of an interval homeomorphism are either preserved or swapped. -/
lemma intervalHomeomorph_endpoints (φ : I ≃ₜ I) :
    ∃ r : Bool, φ 0 = turn r 0 ∧ φ 1 = turn r 1 := by
  rcases Continuous.strictMono_of_inj φ.continuous φ.injective with hm | ha
  · refine ⟨false, ?_, ?_⟩
    · change φ 0 = 0
      apply bot_unique
      obtain ⟨x, hx⟩ := φ.surjective 0
      calc φ 0 ≤ φ x := hm.monotone x.property.1
           _ = 0 := hx
    · change φ 1 = 1
      apply top_unique
      obtain ⟨x, hx⟩ := φ.surjective 1
      calc (1 : I) = φ x := hx.symm
           _ ≤ φ 1 := hm.monotone x.property.2
  · refine ⟨true, ?_, ?_⟩
    · change φ 0 = unitInterval.symm 0
      rw [symm_zero]
      apply top_unique
      obtain ⟨x, hx⟩ := φ.surjective 1
      calc (1 : I) = φ x := hx.symm
           _ ≤ φ 0 := ha.antitone x.property.1
    · change φ 1 = unitInterval.symm 1
      rw [symm_one]
      apply bot_unique
      obtain ⟨x, hx⟩ := φ.surjective 0
      calc φ 1 ≤ φ x := ha.antitone x.property.2
           _ = 0 := hx

end WP.Topology.RationalNativeGraph

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology.RationalNativeGraph

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)

def frontierVertexMap (v : fundamentalVertices Γ C o f) : ActualVertex Γ C o f := by
  classical
  exact ⟨fundamentalProjection Γ C o v.val, Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩

def frontierParameter (e : TrueFace f) : I ≃ₜ I :=
  (exists_projectedFaceParameter Γ C o f hcompact hmodel hInv hc e).choose

lemma frontierParameter_spec (e : TrueFace f) (t : I) :
    actualNativeArc Γ C o f hcompact hmodel (trueFaceProjectionIndex Γ C o f e)
      (frontierParameter Γ C o hInv hc f hcompact hmodel e t) =
      fundamentalProjection Γ C o (nativeFaceArc Γ C o f hcompact hmodel e t) :=
  (exists_projectedFaceParameter Γ C o f hcompact hmodel hInv hc e).choose_spec t

def frontierReverse (e : TrueFace f) : Bool :=
  (intervalHomeomorph_endpoints (frontierParameter Γ C o hInv hc f hcompact hmodel e)).choose

lemma frontierParameter_endpoints (e : TrueFace f) :
    frontierParameter Γ C o hInv hc f hcompact hmodel e 0 =
        turn (frontierReverse Γ C o hInv hc f hcompact hmodel e) 0 ∧
      frontierParameter Γ C o hInv hc f hcompact hmodel e 1 =
        turn (frontierReverse Γ C o hInv hc f hcompact hmodel e) 1 :=
  (intervalHomeomorph_endpoints
    (frontierParameter Γ C o hInv hc f hcompact hmodel e)).choose_spec

lemma frontierProjection_vertex (v : fundamentalVertices Γ C o f) :
    frontierProjection Γ C o f hcompact hmodel hInv hc
      (vertex (upstairsFrontierGraph Γ C o f hcompact hmodel) v) =
      vertex (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
        (frontierVertexMap Γ C o f v) := rfl

lemma frontierProjection_arc (e : TrueFace f) (t : I) :
    frontierProjection Γ C o f hcompact hmodel hInv hc
      (arc (upstairsFrontierGraph Γ C o f hcompact hmodel) e t) =
      arc (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
        (trueFaceProjectionIndex Γ C o f e)
        (frontierParameter Γ C o hInv hc f hcompact hmodel e t) :=
  Subtype.ext (frontierParameter_spec Γ C o hInv hc f hcompact hmodel e t).symm

lemma frontier_start_compat (e : TrueFace f) :
    vertex (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
        (frontierVertexMap Γ C o f (start (upstairsFrontierGraph Γ C o f hcompact hmodel) e)) =
      arc (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
        (trueFaceProjectionIndex Γ C o f e)
        (turn (frontierReverse Γ C o hInv hc f hcompact hmodel e) 0) := by
  rw [← frontierProjection_vertex Γ C o hInv hc f hcompact hmodel, start_value,
    frontierProjection_arc, (frontierParameter_endpoints Γ C o hInv hc f hcompact hmodel e).1]

lemma frontier_finish_compat (e : TrueFace f) :
    vertex (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
        (frontierVertexMap Γ C o f (finish (upstairsFrontierGraph Γ C o f hcompact hmodel) e)) =
      arc (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
        (trueFaceProjectionIndex Γ C o f e)
        (turn (frontierReverse Γ C o hInv hc f hcompact hmodel e) 1) := by
  rw [← frontierProjection_vertex Γ C o hInv hc f hcompact hmodel, finish_value,
    frontierProjection_arc, (frontierParameter_endpoints Γ C o hInv hc f hcompact hmodel e).2]

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Topology.RationalNativeGraph

variable {X Y V J V' J' : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (d : Data X V J) (d' : Data Y V' J')
variable (ν : V → V') (edgeMap : J → J') (r : J → Bool)
variable (h₀ : ∀ j, vertex d' (ν (start d j)) = arc d' (edgeMap j) (turn (r j) 0))
variable (h₁ : ∀ j, vertex d' (ν (finish d j)) = arc d' (edgeMap j) (turn (r j) 1))
variable (φ : J → I ≃ₜ I)
variable (hφ₀ : ∀ j, φ j 0 = turn (r j) 0) (hφ₁ : ∀ j, φ j 1 = turn (r j) 1)

def blendedLift (a : I) : Parameters (V := V) (J := J) → Space d' :=
  Sum.elim (fun v => vertex d' (ν v)) (fun p => arc d' (edgeMap p.1)
    (Icc.convexComb (φ p.1 p.2) (turn (r p.1) p.2) a))

include h₀ h₁ hφ₀ hφ₁ in
lemma blendedLift_arc_vertex (a : I) (j : J) (t : I) (v : V)
    (h : arc d j t = vertex d v) :
    blendedLift d' ν edgeMap r φ a (.inr (j, t)) =
      blendedLift d' ν edgeMap r φ a (.inl v) := by
  rcases (arc_mem_vertexSet_iff d j t).mp ⟨v, h.symm⟩ with rfl | rfl
  · have hv := space_vertex_injective d ((start_value d j).trans h)
    change arc d' (edgeMap j) (Icc.convexComb _ _ a) = _
    rw [hφ₀ j, Icc.convexComb_eq]
    exact (h₀ j).symm.trans (congrArg (fun k => vertex d' (ν k)) hv)
  · have hv := space_vertex_injective d ((finish_value d j).trans h)
    change arc d' (edgeMap j) (Icc.convexComb _ _ a) = _
    rw [hφ₁ j, Icc.convexComb_eq]
    exact (h₁ j).symm.trans (congrArg (fun k => vertex d' (ν k)) hv)

include h₀ h₁ hφ₀ hφ₁ in
lemma blendedLift_fibers (a : I) (p q : Parameters (V := V) (J := J))
    (h : parameterMap d p = parameterMap d q) :
    blendedLift d' ν edgeMap r φ a p = blendedLift d' ν edgeMap r φ a q := by
  rcases p with v | ⟨i, s⟩ <;> rcases q with w | ⟨j, t⟩
  · exact congrArg (fun k => vertex d' (ν k)) (space_vertex_injective d h)
  · exact (blendedLift_arc_vertex d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ a j t v h.symm).symm
  · exact blendedLift_arc_vertex d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ a i s w h
  · by_cases ht₀ : t = 0
    · subst t
      have he := blendedLift_arc_vertex d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ a i s
        (start d j) (h.trans (start_value d j).symm)
      exact he.trans (blendedLift_arc_vertex d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ a j 0
        (start d j) (start_value d j).symm).symm
    · by_cases ht₁ : t = 1
      · subst t
        have he := blendedLift_arc_vertex d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ a i s
          (finish d j) (h.trans (finish_value d j).symm)
        exact he.trans (blendedLift_arc_vertex d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ a j 1
          (finish d j) (finish_value d j).symm).symm
      · obtain ⟨hij, hst⟩ := d.fibers i j s t
          (lt_of_le_of_ne t.property.1 (fun e => ht₀ (Subtype.ext e.symm)))
          (lt_of_le_of_ne t.property.2 (fun e => ht₁ (Subtype.ext e)))
          (congrArg Subtype.val h)
        subst j
        subst t
        rfl

variable [TopologicalSpace V] [DiscreteTopology V]
variable [TopologicalSpace J] [DiscreteTopology J]

lemma continuous_blendedLift :
    Continuous (fun p : I × Parameters (V := V) (J := J) =>
      blendedLift d' ν edgeMap r φ p.1 p.2) := by
  let e : I × (V ⊕ (J × I)) ≃ₜ (I × V) ⊕ (I × (J × I)) :=
    Homeomorph.prodSumDistrib
  apply e.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · change Continuous (fun p : I × V => vertex d' (ν p.2))
    exact (show Continuous (fun v : V => vertex d' (ν v)) from
      continuous_of_discreteTopology).comp continuous_snd
  · change Continuous (fun p : I × (J × I) =>
      arc d' (edgeMap p.2.1) (Icc.convexComb (φ p.2.1 p.2.2)
        (turn (r p.2.1) p.2.2) p.1))
    have hc : Continuous (fun p : J × (I × I) =>
        arc d' (edgeMap p.1) (Icc.convexComb (φ p.1 p.2.2)
          (turn (r p.1) p.2.2) p.2.1)) :=
      continuous_prod_of_discrete_left.mpr (fun j => (continuous_arc d' (edgeMap j)).comp
        (Icc.continuous_convexComb_prod.comp
          (((φ j).continuous.comp continuous_snd).prodMk
            (((continuous_turn (r j)).comp continuous_snd).prodMk continuous_fst))))
    exact hc.comp (show Continuous (fun p : I × (J × I) =>
      (p.2.1, (p.1, p.2.2))) by fun_prop)

variable [Finite V] [Finite J] [T2Space X]

def parameterProductMap : I × Parameters (V := V) (J := J) → I × Space d :=
  Prod.map id (parameterMap d)

lemma parameterProductMap_quotient : IsQuotientMap (parameterProductMap d) :=
  (isProperMap_id.prodMap (parameterMap_proper d)).isClosedMap.isQuotientMap
    (continuous_id.prodMap (continuous_parameterMap d))
    (Function.Surjective.prodMap Function.surjective_id (parameterMap_surjective d))

include h₀ h₁ hφ₀ hφ₁ in
omit [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J] [DiscreteTopology J]
  [Finite V] [Finite J] [T2Space X] in
lemma blendedLift_product_fibers (p q : I × Parameters (V := V) (J := J))
    (h : parameterProductMap d p = parameterProductMap d q) :
    blendedLift d' ν edgeMap r φ p.1 p.2 = blendedLift d' ν edgeMap r φ q.1 q.2 := by
  have ht : p.1 = q.1 := congrArg (fun x : I × Space d => x.1) h
  have hp : parameterMap d p.2 = parameterMap d q.2 := congrArg (fun x : I × Space d => x.2) h
  rw [ht]
  exact blendedLift_fibers d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ q.1 p.2 q.2 hp

def reparamBlend : I × Space d → Space d' :=
  descend (parameterProductMap d) (parameterProductMap_quotient d).surjective
    (fun p => blendedLift d' ν edgeMap r φ p.1 p.2)
    (blendedLift_product_fibers d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁)

lemma reparamBlend_parameter (a : I) (p : Parameters (V := V) (J := J)) :
    reparamBlend d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ (a, parameterMap d p) =
      blendedLift d' ν edgeMap r φ a p :=
  descend_comp (parameterProductMap d) (parameterProductMap_quotient d).surjective _ _ (a, p)

/-- A genuine quotient-product homotopy, fixing every vertex throughout. -/
def reparamHomotopy (g : C(Space d, Space d'))
    (hv : ∀ v, g (vertex d v) = vertex d' (ν v))
    (ha : ∀ j t, g (arc d j t) = arc d' (edgeMap j) (φ j t)) :
    ContinuousMap.Homotopy g (normalizedMap d d' ν edgeMap r h₀ h₁) where
  toFun := reparamBlend d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁
  continuous_toFun := continuous_descend (parameterProductMap d)
    (parameterProductMap_quotient d) _ _ (continuous_blendedLift d' ν edgeMap r φ)
  map_zero_left x := by
    obtain ⟨p, rfl⟩ := parameterMap_surjective d x
    rw [reparamBlend_parameter]
    rcases p with v | ⟨j, t⟩
    · exact (hv v).symm
    · change arc d' (edgeMap j) (Icc.convexComb _ _ 0) = g (arc d j t)
      rw [Icc.convexComb_zero]
      exact (ha j t).symm
  map_one_left x := by
    obtain ⟨p, rfl⟩ := parameterMap_surjective d x
    rw [reparamBlend_parameter]
    rcases p with v | ⟨j, t⟩
    · exact (normalizedMap_vertex d d' ν edgeMap r h₀ h₁ v).symm
    · change arc d' (edgeMap j) (Icc.convexComb _ _ 1) =
        normalizedMap d d' ν edgeMap r h₀ h₁ (arc d j t)
      rw [Icc.convexComb_one, normalizedMap_arc]

lemma reparamHomotopy_vertex (g : C(Space d, Space d'))
    (hv : ∀ v, g (vertex d v) = vertex d' (ν v))
    (ha : ∀ j t, g (arc d j t) = arc d' (edgeMap j) (φ j t)) (a : I) (v : V) :
    reparamHomotopy d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ g hv ha (a, vertex d v) =
      vertex d' (ν v) :=
  reparamBlend_parameter d d' ν edgeMap r h₀ h₁ φ hφ₀ hφ₁ a (.inl v)

end WP.Topology.RationalNativeGraph

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology WP.Topology.RationalNativeGraph

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)

/-- The normalized map uses the same actual vertices and projected face directory. -/
def frontierNormalizedMap :
    C((upstairsFrontierGraph Γ C o f hcompact hmodel).carrier,
      (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel).carrier) := by
  letI : TopologicalSpace (TrueFace f) := ⊥
  letI : DiscreteTopology (TrueFace f) := ⟨rfl⟩
  exact normalizedMap (upstairsFrontierGraph Γ C o f hcompact hmodel)
    (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
    (frontierVertexMap Γ C o f) (trueFaceProjectionIndex Γ C o f)
    (frontierReverse Γ C o hInv hc f hcompact hmodel)
    (frontier_start_compat Γ C o hInv hc f hcompact hmodel)
    (frontier_finish_compat Γ C o hInv hc f hcompact hmodel)

/-- The true original qK frontier restriction is homotopic to its signed normalization. -/
def frontierProjectionHomotopy : ContinuousMap.Homotopy
    (frontierProjection Γ C o f hcompact hmodel hInv hc)
    (frontierNormalizedMap Γ C o hInv hc f hcompact hmodel) := by
  letI : TopologicalSpace (TrueFace f) := ⊥
  letI : DiscreteTopology (TrueFace f) := ⟨rfl⟩
  exact reparamHomotopy (upstairsFrontierGraph Γ C o f hcompact hmodel)
    (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
    (frontierVertexMap Γ C o f) (trueFaceProjectionIndex Γ C o f)
    (frontierReverse Γ C o hInv hc f hcompact hmodel)
    (frontier_start_compat Γ C o hInv hc f hcompact hmodel)
    (frontier_finish_compat Γ C o hInv hc f hcompact hmodel)
    (frontierParameter Γ C o hInv hc f hcompact hmodel)
    (fun j => (frontierParameter_endpoints Γ C o hInv hc f hcompact hmodel j).1)
    (fun j => (frontierParameter_endpoints Γ C o hInv hc f hcompact hmodel j).2)
    (frontierProjection Γ C o f hcompact hmodel hInv hc)
    (frontierProjection_vertex Γ C o hInv hc f hcompact hmodel)
    (frontierProjection_arc Γ C o hInv hc f hcompact hmodel)

lemma frontierProjection_homology_eq (n : ℕ) :
    RationalHomology.map (frontierProjection Γ C o f hcompact hmodel hInv hc) n =
      RationalHomology.map (frontierNormalizedMap Γ C o hInv hc f hcompact hmodel) n :=
  RationalHomology.map_eq_of_homotopic
    ⟨frontierProjectionHomotopy Γ C o hInv hc f hcompact hmodel⟩ n

end WP.Geometry.HyperbolicModel.ConvexDomain
