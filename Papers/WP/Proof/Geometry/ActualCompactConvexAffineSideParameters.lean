import Papers.WP.Proof.Topology.FiniteNativeGraphEdgeHomeomorph
import Papers.WP.Proof.Topology.ClosedDiskPrescribedBoundaryHomeomorph

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology WP.Topology.RationalNativeGraph
open WP.Topology.PrescribedSphereExtension

/-- The affine parameter reversal retains the two endpoint labels. -/
def affineTurnHomeomorph (r : Bool) : I ≃ₜ I :=
  if r then unitInterval.symmHomeomorph else Homeomorph.refl I

lemma affineTurnHomeomorph_apply (r : Bool) (t : I) :
    affineTurnHomeomorph r t = turn r t := by cases r <;> rfl

lemma affineTurnHomeomorph_symm_apply (r : Bool) (t : I) :
    (affineTurnHomeomorph r).symm t = turn r t := by cases r <;> rfl

lemma turn_twice (r : Bool) (t : I) : turn r (turn r t) = t := by
  cases r
  · rfl
  · exact unitInterval.symm_symm t

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)

/-- This actual interval homeomorphism fixes the original, distinct upstairs endpoints. -/
def frontierStraighteningParameter (j : TrueFace f) : I ≃ₜ I :=
  (frontierParameter Γ C o hInv hc f hcompact hmodel j).trans
    (affineTurnHomeomorph (frontierReverse Γ C o hInv hc f hcompact hmodel j))

lemma frontierStraighteningParameter_apply (j : TrueFace f) (t : I) :
    frontierStraighteningParameter Γ C o hInv hc f hcompact hmodel j t =
      turn (frontierReverse Γ C o hInv hc f hcompact hmodel j)
        (frontierParameter Γ C o hInv hc f hcompact hmodel j t) :=
  affineTurnHomeomorph_apply _ _

lemma frontierStraighteningParameter_zero (j : TrueFace f) :
    frontierStraighteningParameter Γ C o hInv hc f hcompact hmodel j 0 = 0 := by
  change affineTurnHomeomorph _ (frontierParameter Γ C o hInv hc f hcompact hmodel j 0) = 0
  rw [affineTurnHomeomorph_apply, (frontierParameter_endpoints Γ C o hInv hc f
    hcompact hmodel j).1, turn_twice]

lemma frontierStraighteningParameter_one (j : TrueFace f) :
    frontierStraighteningParameter Γ C o hInv hc f hcompact hmodel j 1 = 1 := by
  change affineTurnHomeomorph _ (frontierParameter Γ C o hInv hc f hcompact hmodel j 1) = 1
  rw [affineTurnHomeomorph_apply, (frontierParameter_endpoints Γ C o hInv hc f
    hcompact hmodel j).2, turn_twice]

lemma frontierStraighteningParameter_symm_apply (j : TrueFace f) (t : I) :
    (frontierStraighteningParameter Γ C o hInv hc f hcompact hmodel j).symm t =
      (frontierParameter Γ C o hInv hc f hcompact hmodel j).symm
        (turn (frontierReverse Γ C o hInv hc f hcompact hmodel j) t) := by
  change (frontierParameter Γ C o hInv hc f hcompact hmodel j).symm
    ((affineTurnHomeomorph _).symm t) = _
  rw [affineTurnHomeomorph_symm_apply]

/-- A homeomorphism of the complete actual frontier, preserving every original vertex. -/
def frontierStraighteningHomeomorph :
    (upstairsFrontierGraph Γ C o f hcompact hmodel).carrier ≃ₜ
      (upstairsFrontierGraph Γ C o f hcompact hmodel).carrier := by
  letI : TopologicalSpace (TrueFace f) := ⊥
  letI : DiscreteTopology (TrueFace f) := ⟨rfl⟩
  exact finiteEdgeReparamHomeomorph (upstairsFrontierGraph Γ C o f hcompact hmodel)
    (frontierStraighteningParameter Γ C o hInv hc f hcompact hmodel)
    (frontierStraighteningParameter_zero Γ C o hInv hc f hcompact hmodel)
    (frontierStraighteningParameter_one Γ C o hInv hc f hcompact hmodel)

lemma frontierStraighteningHomeomorph_vertex (v : fundamentalVertices Γ C o f) :
    frontierStraighteningHomeomorph Γ C o hInv hc f hcompact hmodel
      (vertex (upstairsFrontierGraph Γ C o f hcompact hmodel) v) =
        vertex (upstairsFrontierGraph Γ C o f hcompact hmodel) v := by
  let : TopologicalSpace (TrueFace f) := ⊥
  let : DiscreteTopology (TrueFace f) := ⟨rfl⟩
  exact finiteEdgeReparamHomeomorph_vertex _ _ _ _ v

lemma frontierStraighteningHomeomorph_arc (j : TrueFace f) (t : I) :
    frontierStraighteningHomeomorph Γ C o hInv hc f hcompact hmodel
      (arc (upstairsFrontierGraph Γ C o f hcompact hmodel) j t) =
        arc (upstairsFrontierGraph Γ C o f hcompact hmodel) j
          (frontierStraighteningParameter Γ C o hInv hc f hcompact hmodel j t) := by
  let : TopologicalSpace (TrueFace f) := ⊥
  let : DiscreteTopology (TrueFace f) := ⟨rfl⟩
  exact finiteEdgeReparamHomeomorph_arc _ _ _ _ j t

variable (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
variable (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)

/-- Transport the prescribed frontier map to the sphere of the very same disk witness. -/
def actualStraighteningSphereHomeomorph : RationalSingleDisk.Sphere ≃ₜ
    RationalSingleDisk.Sphere :=
  (sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF).trans
    ((frontierStraighteningHomeomorph Γ C o hInv hc f hcompact hmodel).trans
      (sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF).symm)

/-- The same actual compact polygon, with its prescribed nonlinear edge parameters straightened. -/
def affineSideParameterHomeomorph : fundamentalDomain Γ C o ≃ₜ fundamentalDomain Γ C o :=
  e.symm.trans ((closedBallExtension
    (actualStraighteningSphereHomeomorph Γ C o hInv hc f hcompact hmodel e hF)).trans e)

lemma affineSideParameterHomeomorph_frontier
    (z : (upstairsFrontierGraph Γ C o f hcompact hmodel).carrier) :
    affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF z.val =
      (frontierStraighteningHomeomorph Γ C o hInv hc f hcompact hmodel z).val := by
  let sphereMap := sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF
  let B := frontierStraighteningHomeomorph Γ C o hInv hc f hcompact hmodel
  let s := sphereMap.symm z
  have hs : sphereMap s = z := sphereMap.apply_symm_apply z
  have he : e ⟨s.val, sphere_subset_closedBall s.property⟩ = z.val :=
    congrArg Subtype.val hs
  change e (closedBallExtension (actualStraighteningSphereHomeomorph Γ C o hInv hc f
    hcompact hmodel e hF) (e.symm z.val)) = (B z).val
  rw [← he, e.symm_apply_apply]
  have harg : closedBallExtension (actualStraighteningSphereHomeomorph Γ C o hInv hc f
      hcompact hmodel e hF) ⟨s.val, sphere_subset_closedBall s.property⟩ =
        ⟨(actualStraighteningSphereHomeomorph Γ C o hInv hc f hcompact hmodel e hF s).val,
          sphere_subset_closedBall
            (actualStraighteningSphereHomeomorph Γ C o hInv hc f hcompact hmodel
              e hF s).property⟩ :=
    Subtype.ext (closedBallExtension_sphere _ s)
  rw [harg]
  change (sphereMap (sphereMap.symm (B (sphereMap s)))).val = (B z).val
  rw [sphereMap.apply_symm_apply, hs]

lemma affineSideParameterHomeomorph_vertex (v : fundamentalVertices Γ C o f) :
    affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF v.val = v.val :=
  (affineSideParameterHomeomorph_frontier Γ C o hInv hc f hcompact hmodel e hF
    (vertex (upstairsFrontierGraph Γ C o f hcompact hmodel) v)).trans
    (congrArg Subtype.val (frontierStraighteningHomeomorph_vertex Γ C o hInv hc f
      hcompact hmodel v))

lemma affineSideParameterHomeomorph_arc (j : TrueFace f) (t : I) :
    affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF
      (nativeFaceArc Γ C o f hcompact hmodel j t) =
        nativeFaceArc Γ C o f hcompact hmodel j
          (turn (frontierReverse Γ C o hInv hc f hcompact hmodel j)
            (frontierParameter Γ C o hInv hc f hcompact hmodel j t)) := by
  have he := (affineSideParameterHomeomorph_frontier Γ C o hInv hc f hcompact hmodel e hF
    (arc (upstairsFrontierGraph Γ C o f hcompact hmodel) j t)).trans
    (congrArg Subtype.val (frontierStraighteningHomeomorph_arc Γ C o hInv hc f
      hcompact hmodel j t))
  change _ = nativeFaceArc Γ C o f hcompact hmodel j
    (frontierStraighteningParameter Γ C o hInv hc f hcompact hmodel j t) at he
  rw [frontierStraighteningParameter_apply] at he
  exact he

lemma affineSideParameterHomeomorph_symm_arc (j : TrueFace f) (t : I) :
    (affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm
      (nativeFaceArc Γ C o f hcompact hmodel j t) =
        nativeFaceArc Γ C o f hcompact hmodel j
          ((frontierParameter Γ C o hInv hc f hcompact hmodel j).symm
            (turn (frontierReverse Γ C o hInv hc f hcompact hmodel j) t)) := by
  apply (affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).injective
  rw [Homeomorph.apply_symm_apply, affineSideParameterHomeomorph_arc,
    Homeomorph.apply_symm_apply, turn_twice]

/-- The original qK, conjugated by the single actual disk homeomorphism. -/
lemma affineSideParameter_projection_arc (j : TrueFace f) (t : I) :
    fundamentalProjection Γ C o
      ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm
        (nativeFaceArc Γ C o f hcompact hmodel j t)) =
      actualNativeArc Γ C o f hcompact hmodel (trueFaceProjectionIndex Γ C o f j)
        (turn (frontierReverse Γ C o hInv hc f hcompact hmodel j) t) := by
  rw [affineSideParameterHomeomorph_symm_arc]
  rw [← frontierParameter_spec Γ C o hInv hc f hcompact hmodel j,
    Homeomorph.apply_symm_apply]

lemma affineSideParameter_projection_vertex (v : fundamentalVertices Γ C o f) :
    fundamentalProjection Γ C o
      ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm v.val) =
        (frontierVertexMap Γ C o f v).val := by
  have he := affineSideParameterHomeomorph_vertex Γ C o hInv hc f hcompact hmodel e hF v
  have hv : (affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm
      v.val = v.val := by
    apply (affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).injective
    exact (Homeomorph.apply_symm_apply _ _).trans he.symm
  rw [hv]
  rfl

/-- Exact interior fibers, retaining edge indices and both endpoint labels even for loops. -/
lemma affineSideParameter_interior_fibers (j k : TrueFace f) (s t : I)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1) :
    fundamentalProjection Γ C o
        ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm
          (nativeFaceArc Γ C o f hcompact hmodel j s)) =
      fundamentalProjection Γ C o
        ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm
          (nativeFaceArc Γ C o f hcompact hmodel k t)) ↔
    trueFaceProjectionIndex Γ C o f j = trueFaceProjectionIndex Γ C o f k ∧
      turn (frontierReverse Γ C o hInv hc f hcompact hmodel j) s =
        turn (frontierReverse Γ C o hInv hc f hcompact hmodel k) t := by
  rw [affineSideParameter_projection_arc, affineSideParameter_projection_arc]
  constructor
  · exact actualNativeArc_fibers Γ C o f hcompact hmodel hInv hc _ _ _ _
      ((turn_mem_open _ _).mpr ht)
  · rintro ⟨hjk, hst⟩
    rw [hjk, hst]

lemma affineSideParameter_vertex_fibers (v w : fundamentalVertices Γ C o f) :
    fundamentalProjection Γ C o
        ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm v.val) =
      fundamentalProjection Γ C o
        ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm w.val) ↔
      frontierVertexMap Γ C o f v = frontierVertexMap Γ C o f w := by
  rw [affineSideParameter_projection_vertex, affineSideParameter_projection_vertex]
  exact Subtype.coe_inj

/-- The bulk triangle retains the original χ from this very disk witness. -/
lemma affineSideParameter_characteristic (x : closedBall (0 : Fin 2 → ℝ) 1) :
    fundamentalProjection Γ C o
      ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm (e x)) =
    characteristicFromDisk Γ C o e
      ((closedBallExtension (actualStraighteningSphereHomeomorph Γ C o hInv hc f
        hcompact hmodel e hF)).symm x).val := by
  rw [characteristicFromDisk_value]
  change fundamentalProjection Γ C o (e ((closedBallExtension
    (actualStraighteningSphereHomeomorph Γ C o hInv hc f hcompact hmodel e hF)).symm
      (e.symm (e x)))) = _
  rw [e.symm_apply_apply]

end WP.Geometry.HyperbolicModel.ConvexDomain
