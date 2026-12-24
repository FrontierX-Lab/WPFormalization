import Papers.WP.Proof.Geometry.CarrierMonodromy.Neighborhood
import Papers.WP.Proof.Geometry.CarrierMonodromy.Stabilizer
import Papers.WP.Proof.Topology.FiniteGraph.ThreeEdgeRoutedGenerators

/-! The actual deck period represented by two consecutive edges is
one of the original two generators of a routed three-edge contact spine. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CarrierMonodromy

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.Topology.FiniteGraphPI1
open WP.V5.Local WP.V5.Local.Joint

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S))

local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

/-- Lifting the route between two basepoints within the same carrier component
preserves each actual matrix in the literal based monodromy subgroup. -/
theorem carrierDeckGroup_eq_of_joined_basepoints (K : Set S.Point) {x y : ℍ}
    (hx : S.project x ∈ K) (hy : S.project y ∈ K)
    (h : JoinedIn (S.project ⁻¹' K) x y) :
    carrierDeckGroup S hc l K x hx = carrierDeckGroup S hc l K y hy := by
  ext g
  rw [mem_carrierDeckGroup_iff_joinedIn,mem_carrierDeckGroup_iff_joinedIn]
  exact ⟨fun hg => h.symm.trans (hg.trans (joinedIn_smul S hc l K g h)),
    fun hg => h.trans (hg.trans (joinedIn_smul S hc l K g h.symm))⟩

variable (N : EmbeddedNetwork.{u, 0} S.Point)

theorem network_orientedEdgePath_apply (e : N.Edge) (t : unitInterval) :
    letI := networkCW N
    (orientedEdgePath ((networkCW_one_cells_equiv N).symm e) t).val =
      N.curve e (N.start e + (t : ℝ) * (N.finish e - N.start e)) := by
  let : CWComplex (univ : Set N.support) := networkCW N
  change (edgeSupportCell N e (edgeParameter t)).val = _
  rw [edgeSupportCell_coe N e (edgeParameter_mem_closedBall t)]
  rw [edgeCellEquiv_apply]
  unfold edgeCharacteristic edgeCoordinate edgeParameter
  congr 1
  ring

private theorem path_trans_pointwise
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a₀ a₁ a₂ : A} {b₀ b₁ b₂ : B} (f : A → C) (g : B → C)
    (p : Path a₀ a₁) (q : Path a₁ a₂) (r : Path b₀ b₁) (s : Path b₁ b₂)
    (hp : ∀ t : unitInterval, f (p t) = g (r t))
    (hq : ∀ t : unitInterval, f (q t) = g (s t)) (t : unitInterval) :
    f ((p.trans q) t) = g ((r.trans s) t) := by
  simp only [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

variable [PreconnectedSpace N.support]

set_option maxHeartbeats 900000 in
-- The actual CW paths and dependent matrix lifts require several endpoint casts.
/-- The literal waist period and one more matrix generate the entire carrier
when two consecutive physical edges form the waist of a three-edge spine. -/
theorem carrierSubgroup_generators_of_two_edge_period
    (D : NeighborhoodData N) (E : Fin 3 ≃ N.Edge)
    (z y : ℍ) (hzN : S.project z ∈ N.support) (hzD : S.project z ∈ D.region)
    (δ : l.group) (A : Path z y) (B : Path y (δ • z))
    (hA : ∀ t : unitInterval, S.project (A t) =
      N.curve (E 0) (N.start (E 0) + (t : ℝ) * (N.finish (E 0) - N.start (E 0))))
    (hB : ∀ t : unitInterval, S.project (B t) =
      N.curve (E 1) (N.start (E 1) + (t : ℝ) * (N.finish (E 1) - N.start (E 1))))
    (hNe : S.project z ≠ S.project y) :
    ∃ γ : l.group, Subgroup.closure ({(δ : SL(2, ℝ)), (γ : SL(2, ℝ))} :
      Set SL(2, ℝ)) = carrierSubgroup S hc l D.region z hzD := by
  classical
  let : CWComplex (univ : Set N.support) := networkCW N
  let : CWComplex.Finite (univ : Set N.support) := networkCW_finite N
  let V := E.trans (networkCW_one_cells_equiv N).symm
  let v₀ := leftVertex (V 0)
  let v₁ := rightVertex (V 0)
  let x : N.support := ⟨S.project z,hzN⟩
  let a := orientedEdgePath (V 0)
  let b := orientedEdgePath (V 1)
  have ha (t : unitInterval) : (a t).val = S.project (A t) :=
    (network_orientedEdgePath_apply S N (E 0) t).trans (hA t).symm
  have hb (t : unitInterval) : (b t).val = S.project (B t) :=
    (network_orientedEdgePath_apply S N (E 1) t).trans (hB t).symm
  have h₀ : vertexPoint v₀ = x := by
    apply Subtype.ext
    rw [← a.source,ha,A.source]
  have h₁ : leftVertex (V 1) = v₁ := by
    apply vertexPoint_injective
    apply Subtype.ext
    rw [← b.source,← a.target,hb,ha,B.source,A.target]
  have h₂ : rightVertex (V 1) = v₀ := by
    apply vertexPoint_injective
    apply Subtype.ext
    rw [← b.target,← a.source,hb,ha,B.target,A.source,source_project_smul S hc l]
  have h01 : v₀ ≠ v₁ := by
    intro he
    apply hNe
    calc
      S.project z = (a 0).val := by rw [ha,A.source]
      _ = (vertexPoint v₀).val := congrArg Subtype.val a.source
      _ = (vertexPoint v₁).val := congrArg (fun q => (vertexPoint q).val) he
      _ = (a 1).val := congrArg Subtype.val a.target.symm
      _ = S.project y := by rw [ha,A.target]
  let p₀ := (Path.refl x).cast rfl h₀
  let p₁ := p₀.trans a
  let P (v : Vertex (X := N.support)) : Path x (vertexPoint v) :=
    if h : v = v₁ then p₁.cast rfl (congrArg vertexPoint h)
    else if h : v = v₀ then p₀.cast rfl (congrArg vertexPoint h)
    else vertexPath x v
  have hP₀ : P v₀ = p₀ := by simp [P,h01]
  have hP₁ : P v₁ = p₁ := by simp [P]
  have ht : P (rightVertex (V 0)) = (P (leftVertex (V 0))).trans a := by
    change P v₁ = (P v₀).trans a
    rw [hP₀,hP₁]
  let f := carrierMonodromy S hc l N.support z hzN
  let q := (P (leftVertex (V 1))).trans (b.trans (P (rightVertex (V 1))).symm)
  let F := ((Path.refl z).trans A).trans (B.trans (Path.refl (δ • z)))
  have hLeft (t : unitInterval) : ((P (leftVertex (V 1))) t).val =
      S.project (((Path.refl z).trans A) t) := by
    rw [h₁,hP₁]
    simp only [p₁,Path.trans_apply]
    split_ifs <;> simp [p₀,ha,x]
  have hRight (t : unitInterval) : ((P (rightVertex (V 1))).symm t).val =
      S.project (δ • z) := by
    rw [h₂,hP₀]
    simp [p₀,x,source_project_smul S hc l]
  have hP (t : unitInterval) : S.project (F t) = (q t).val :=
    path_trans_pointwise S.project Subtype.val _ _ _ _ (fun s => (hLeft s).symm)
      (path_trans_pointwise S.project Subtype.val _ _ _ _
        (fun s => (hb s).symm) (fun s => (hRight s).symm)) t
  have hw : f (cwRoutedGenerator P (V 1)) = MulOpposite.op δ := by
    rw [cwRoutedGenerator_eq_path]
    exact carrierMonodromy_of_lift S hc l N.support z hzN δ q F hP
  have hImage := cwRoutedGenerator_three_edges_range (fun n hn => networkCW_high_cells_empty N n hn)
    f V P ht
  rw [hw] at hImage
  let γ := MulOpposite.unop (f (cwRoutedGenerator P (V 2)))
  have h := congrArg Subgroup.unop hImage
  rw [Subgroup.unop_closure] at h
  have hPre : MulOpposite.op ⁻¹'
      ({MulOpposite.op δ, f (cwRoutedGenerator P (V 2))} : Set l.groupᵐᵒᵖ) =
      ({δ,γ} : Set l.group) := by
    ext g
    change (MulOpposite.op g = MulOpposite.op δ ∨
      MulOpposite.op g = f (cwRoutedGenerator P (V 2))) ↔ g = δ ∨ g = γ
    rw [MulOpposite.op_inj,← MulOpposite.op_unop (f (cwRoutedGenerator P (V 2))),
      MulOpposite.op_inj]
  rw [hPre] at h
  change Subgroup.closure ({δ,γ} : Set l.group) =
    carrierDeckGroup S hc l N.support z hzN at h
  refine ⟨γ,?_⟩
  unfold carrierSubgroup
  rw [carrierDeckGroup_eq_spine_of_fixed_homeomorph S hc l N D D.region
    (Homeomorph.refl D.region) (fun _ _ => rfl) z hzN hzD,← h,MonoidHom.map_closure,image_pair]
  rfl

end WP.V5.Stage1.CarrierMonodromy
