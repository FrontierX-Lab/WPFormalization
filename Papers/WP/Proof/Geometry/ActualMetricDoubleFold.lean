import Papers.WP.Proof.Geometry.ActualFiniteCutEvenJointInclusion
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open Set Metric

namespace WP.Geometry.MetricDouble

variable {X : Type u} [MetricSpace X] (A : Set X) [Nonempty A]
local notation "D" => Metric.GlueSpace (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
local notation "L" => Metric.toGlueL (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
local notation "R" => Metric.toGlueR (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe

theorem sum_fold_lipschitz :
    letI := Metric.gluePremetric (Φ := (Subtype.val : A → X))
      (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
    LipschitzWith 1 (Sum.elim id id : X ⊕ X → X) := by
  let := Metric.gluePremetric (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
  apply LipschitzWith.mk_one
  intro p q
  cases p with
  | inl x =>
    cases q with
    | inl y => exact le_rfl
    | inr y => exact (cross_distance_lower A x y).1
  | inr x =>
    cases q with
    | inl y =>
      change dist x y ≤ dist (L y) (R x)
      exact (dist_comm x y).le.trans (cross_distance_lower A y x).1
    | inr y => exact le_rfl

/-- The actual identity-on-both-copies map descended through the SAME separation quotient. -/
def fold : D → X := by
  letI := Metric.gluePremetric (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
  letI : UniformSpace (X ⊕ X) := (Metric.gluePremetric (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe).toUniformSpace
  letI : TopologicalSpace (X ⊕ X) :=
    (Metric.gluePremetric (Φ := (Subtype.val : A → X)) (Ψ := (Subtype.val : A → X))
      isometry_subtype_coe isometry_subtype_coe).toUniformSpace.toTopologicalSpace
  exact SeparationQuotient.lift (Sum.elim id id : X ⊕ X → X)
    (fun _ _ h => (h.map (sum_fold_lipschitz A).continuous).eq)

theorem fold_sides : (∀ x : X, fold A (L x) = x) ∧ (∀ x : X, fold A (R x) = x) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem fold_lipschitz : LipschitzWith 1 (fold A) := by
  have hL := Metric.toGlueL_isometry (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
  have hR := Metric.toGlueR_isometry (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
  apply LipschitzWith.mk_one
  intro x y
  have hx : x ∈ range L ∪ range R := by rw [whole_cover]; trivial
  have hy : y ∈ range L ∪ range R := by rw [whole_cover]; trivial
  rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases hy with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [(fold_sides A).1, (fold_sides A).1, hL.dist_eq]
  · rw [(fold_sides A).1, (fold_sides A).2]
    exact (cross_distance_lower A p q).1
  · rw [(fold_sides A).2, (fold_sides A).1, dist_comm (R p) (L q)]
    exact (dist_comm p q).le.trans (cross_distance_lower A q p).1
  · rw [(fold_sides A).2, (fold_sides A).2, hR.dist_eq]

end WP.Geometry.MetricDouble

open scoped UpperHalfPlane MatrixGroups Topology
open MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge WP.External.HyperbolicPacking
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "P" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz

/-- Honest actual fold in the nonempty branch, and actual single-copy inverse in the empty one. -/
def finiteCutEvenRetraction : (S).Point → (Q).Point := by
  classical
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  by_cases hB : (B).Nonempty
  · letI : Nonempty B := hB.to_subtype
    let i := Classical.choice (exists_wall_of_boundary_nonempty Γ C hi hgeo hB)
    exact fun y => WP.Geometry.MetricDouble.fold B
      ((wallDoubleEquiv Γ C z ho hi hc hconv hgeo i).symm y)
  · exact fun y => (wallEmptyEquiv Γ C z ho hi hc hconv hgeo
      (not_nonempty_iff_eq_empty.mp hB)).symm y

theorem finiteCutEvenRetraction_lipschitz :
    LipschitzWith 1 (finiteCutEvenRetraction Δ hf F hs hd z hz) := by
  classical
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  by_cases hB : (B).Nonempty
  · let : Nonempty B := hB.to_subtype
    let i := Classical.choice (exists_wall_of_boundary_nonempty Γ C hi hgeo hB)
    simp only [finiteCutEvenRetraction, dite_eq_left hB]
    change LipschitzWith 1
      (fun y => WP.Geometry.MetricDouble.fold B
        ((wallDoubleEquiv Γ C z ho hi hc hconv hgeo i).symm y))
    apply LipschitzWith.mk_one
    intro x y
    have h := (WP.Geometry.MetricDouble.fold_lipschitz B).dist_le_mul
      ((wallDoubleEquiv Γ C z ho hi hc hconv hgeo i).symm x)
      ((wallDoubleEquiv Γ C z ho hi hc hconv hgeo i).symm y)
    simpa only [NNReal.coe_one, one_mul, IsometryEquiv.dist_eq] using h
  · simp only [finiteCutEvenRetraction, dite_eq_right hB]
    change LipschitzWith 1
      (wallEmptyEquiv Γ C z ho hi hc hconv hgeo (not_nonempty_iff_eq_empty.mp hB)).symm
    exact (wallEmptyEquiv Γ C z ho hi hc hconv hgeo
      (not_nonempty_iff_eq_empty.mp hB)).symm.isometry.lipschitzWith

theorem finiteCutEvenRetraction_section (p : (Q).Point) :
    finiteCutEvenRetraction Δ hf F hs hd z hz (P p) = p := by
  classical
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  by_cases hB : (B).Nonempty
  · let : Nonempty B := hB.to_subtype
    let i := Classical.choice (exists_wall_of_boundary_nonempty Γ C hi hgeo hB)
    let e := wallDoubleEquiv Γ C z ho hi hc hconv hgeo i
    let L := Metric.toGlueL (Φ := (Subtype.val : B → Space Γ C))
      (Ψ := (Subtype.val : B → Space Γ C)) isometry_subtype_coe isometry_subtype_coe
    have hP : e (L p) = P p := (wallDoubleMap_sides Γ C z ho hi hc hconv hgeo i).1 p
    simp only [finiteCutEvenRetraction, dite_eq_left hB]
    change WP.Geometry.MetricDouble.fold B (e.symm (P p)) = p
    rw [← hP, e.symm_apply_apply]
    exact (WP.Geometry.MetricDouble.fold_sides B).1 p
  · let e := wallEmptyEquiv Γ C z ho hi hc hconv hgeo (not_nonempty_iff_eq_empty.mp hB)
    have hP : e p = P p := congrFun
      (wallEmptyEquiv_whole_forward Γ C z ho hi hc hconv hgeo
        (not_nonempty_iff_eq_empty.mp hB)) p
    simp only [finiteCutEvenRetraction, dite_eq_right hB]
    change e.symm (P p) = p
    rw [← hP, e.symm_apply_apply]

def finiteCutEvenPointMap : C((Q).Point, (S).Point) :=
  ⟨P, (finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).continuous⟩

def finiteCutEvenRetractionMap : C((S).Point, (Q).Point) :=
  ⟨finiteCutEvenRetraction Δ hf F hs hd z hz,
    (finiteCutEvenRetraction_lipschitz Δ hf F hs hd z hz).continuous⟩

theorem finiteCutEvenRetractionMap_comp :
    (finiteCutEvenRetractionMap Δ hf F hs hd z hz).comp
        (finiteCutEvenPointMap Δ hf F hs hd z hz) = ContinuousMap.id (Q).Point := by
  ext p
  exact finiteCutEvenRetraction_section Δ hf F hs hd z hz p

end WP.Geometry.HyperbolicModel.FiniteCut
