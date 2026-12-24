import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ProjectedNetworkVertexDarts
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonEventualAssembly

/-! Every occurrence of a vertex in the original boundary walk is one
of its marked left or right incidence rails. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ}
variable {C : ActualNetworkVertexRails N R angle} (G : ActualNetworkEdgeRails C)
variable (ε : ℝ) (hε : 0 < ε)
variable (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
  ‖originalLiftedDartRail G d (s.val,r)‖ < 1)

variable {p : OrbitSurface Γ} (hp : p ∈ N.vertices)

/-- The original boundary-walk dart in an oriented incidence at the
chosen vertex. The left rail belongs to the incoming reversed dart. -/
def vertexOccurrenceDart (i : Fin (C p hp).n) (incoming : Bool) : NetworkDart N :=
  if incoming then reverseDart N ((C p hp).dart i).val else ((C p hp).dart i).val

/-- Both left and right rail longitudes increase out of the local vertex. -/
def vertexOccurrenceParameter (incoming : Bool) : I ≃ₜ I :=
  originalDartForwardCoordinate incoming

theorem vertexOccurrenceParameter_origin (incoming : Bool) :
    vertexOccurrenceParameter incoming 0 = (if incoming then (1 : I) else 0) := by
  cases incoming
  · rfl
  · exact unitInterval.symm_zero

theorem vertexOccurrenceParameter_involution (incoming : Bool) (s : I) :
    vertexOccurrenceParameter incoming (vertexOccurrenceParameter incoming s) = s := by
  cases incoming
  · rfl
  · exact unitInterval.symm_symm s

/-- Every representative of an original vertex on the boundary walk
is a literal endpoint of one of its actual marked incidence rails. -/
theorem exists_vertexOccurrence_of_dartPoint (q : NetworkDart N × I)
    (hq : dartPoint N q = p) :
    ∃ (i : Fin (C p hp).n) (incoming : Bool),
      q = (vertexOccurrenceDart (C := C) hp i incoming,vertexOccurrenceParameter incoming 0) := by
  let K := C p hp
  obtain h | h := dartPoint_at_vertex N q (hq.symm ▸ hp)
  · let d : DartAt N p := ⟨q.1,h.2.symm.trans hq⟩
    let i := K.dart.symm d
    have he : K.dart i = d := K.dart.apply_symm_apply d
    refine ⟨i,false,Prod.ext ?_ h.1⟩
    change q.1 = (K.dart i).val
    rw [he]
  · let d : DartAt N p := ⟨reverseDart N q.1,
      (reverseDart_start N q.1).trans (h.2.symm.trans hq)⟩
    let i := K.dart.symm d
    have he : K.dart i = d := K.dart.apply_symm_apply d
    refine ⟨i,true,Prod.ext ?_ (h.1.trans unitInterval.symm_zero.symm)⟩
    change q.1 = reverseDart N (K.dart i).val
    rw [he]
    exact ((reverseDart N).symm_apply_apply q.1).symm

/-- The actual germ of a marked occurrence is its original vertex rail
at the common scaled radial parameter. -/
theorem projectedNetworkDartRail_occurrence_germ (i : Fin (C p hp).n) (incoming : Bool) :
    let K := C p hp
    let d := K.dart i
    ∀ᶠ q : I × I in 𝓝 ((vertexOccurrenceParameter incoming) 0,(0 : I)),
      let s := originalVertexDartLongitude (C := C) p hp d (vertexOccurrenceParameter incoming q.1)
      let z := K.railPoint i incoming s (ε/2*q.2.val)
      z ∈ K.chart.target ∧
        projectedNetworkDartRail G ε hε hWidth (vertexOccurrenceDart (C := C) hp i incoming) q =
          K.chart.symm z := by
  have hi : (C p hp).dart.symm ((C p hp).dart i) = i := (C p hp).dart.symm_apply_apply _
  cases incoming
  · have h := projectedNetworkDartRail_start_at_vertex G ε hε hWidth p hp ((C p hp).dart i)
    dsimp only at h ⊢
    rw [hi] at h
    exact h
  · have h := projectedNetworkDartRail_finish_at_vertex G ε hε hWidth p hp ((C p hp).dart i)
    dsimp only at h ⊢
    rw [hi] at h
    rw [show vertexOccurrenceParameter true 0 = (1 : I) from unitInterval.symm_zero]
    exact h

/-- Any open interval neighborhood of a written occurrence contains
parameters for a whole positive ray interval in its original chart. -/
theorem exists_small_original_vertex_longitudes (i : Fin (C p hp).n) (incoming : Bool)
    (U : Set I) (hU : IsOpen U) (hU₀ : vertexOccurrenceParameter incoming 0 ∈ U) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) δ, ∃ t ∈ U,
      originalVertexDartLongitude (C := C) p hp ((C p hp).dart i)
        (vertexOccurrenceParameter incoming t) = s := by
  let W := (vertexOccurrenceParameter incoming) ⁻¹' U
  have hW : IsOpen W := hU.preimage (vertexOccurrenceParameter incoming).continuous
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hU₀)
  let u : I := ⟨min (ρ/2) (1/2),le_min (half_pos hρ).le (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  have hu₀ : 0 < u.val := lt_min (half_pos hρ) (by norm_num)
  have huρ : u.val < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  let f := originalVertexDartLongitude (C := C) p hp ((C p hp).dart i)
  have hf₀ : f 0 = 0 := originalVertexDartLongitude_zero p hp _
  have hfu : 0 < f u := (originalVertexDartLongitude_nonneg p hp _ u).2.mpr hu₀
  have hf : Continuous f := originalVertexDartLongitude_continuous p hp _
  refine ⟨f u,hfu,?_⟩
  intro s hs
  have hs' : s ∈ Icc (f 0) (f u) := hf₀.symm ▸ hs
  obtain ⟨v,hv,hvs⟩ := intermediate_value_Icc (show (0:I) ≤ u from u.property.1)
    hf.continuousOn hs'
  have hvW : v ∈ W := hBall (by
    change dist v.val (0 : ℝ) < ρ
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg v.property.1] using
      ((show v.val ≤ u.val from hv.2).trans_lt huρ))
  exact ⟨vertexOccurrenceParameter incoming v,hvW,
    (congrArg f (vertexOccurrenceParameter_involution incoming v)).trans hvs⟩

end WP.V5.Stage1.GeodesicNeighborhood
