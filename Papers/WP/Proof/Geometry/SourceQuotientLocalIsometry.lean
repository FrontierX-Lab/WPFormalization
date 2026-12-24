import Papers.WP.Proof.Geometry.SourceQuotientMetricBalls
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallMetricRigidity
import Papers.WP.Proof.Geometry.NormalizedEdgeForms
import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes

/-! A local isometry of an actual convex source sheet extends to one
genuine plane isometry, with agreement also at the true boundary. -/

noncomputable section
set_option autoImplicit false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.External.HyperbolicPacking.QuotientSurface

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.CyclicBoundary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

/-- Any nonempty open part of the genuine hyperbolic plane determines a
point by the distances to all its points. -/
theorem eq_of_dist_eq_on_open {V : Set ℍ} (hV : IsOpen V) (hNonempty : V.Nonempty)
    {x y : ℍ} (h : ∀ p ∈ V, dist x p = dist y p) : x = y := by
  by_contra hn
  let f := kleinComparisonAffine x y
  obtain ⟨p, hp⟩ := hNonempty
  have hf (q : ℍ) (hq : q ∈ V) : f (klein q) = 0 :=
    (dist_eq_iff_kleinDistanceForm_zero x y q).mp (by rw [dist_comm q x, dist_comm q y]; exact h q hq)
  have hx : f (klein x) ≠ 0 := by
    intro hz
    have he := (dist_eq_iff_kleinDistanceForm_zero x y x).mpr hz
    exact hn (dist_eq_zero.mp (by simpa only [dist_self] using he.symm))
  have hlin : f.contLinear ≠ 0 := by
    intro he
    have hz := f.contLinear_map_vsub (klein x) (klein p)
    rw [he] at hz
    change 0 = f (klein x) - f (klein p) at hz
    exact hx (by linarith only [hz, hf p hp])
  have hImg : IsOpen (klein '' V) := klein_chart_openEmbedding.isOpenMap V hV
  have hpi : klein p ∈ interior (klein '' V) := by
    rw [hImg.interior_eq]
    exact mem_image_of_mem _ hp
  have hz := supporting_zero_mem_frontier (klein '' V) f hlin
    (by rintro _ ⟨q,hq,rfl⟩; exact (hf q hq).le) (mem_image_of_mem _ hp) (hf p hp)
  exact Set.disjoint_left.mp disjoint_interior_frontier hpi hz

private theorem interior_isDenseIn_domain (S : QuotientSurface.{u})
    (hNonempty : (interior S.domain).Nonempty) :
    closure (interior S.domain) = S.domain := by
  let V := klein '' S.domain
  have hV : Convex ℝ V := convex_klein_image S.domain S.domain_convex
  have hVi : (interior V).Nonempty := by
    obtain ⟨x,hx⟩ := hNonempty
    refine ⟨klein x, ?_⟩
    change x ∈ klein ⁻¹' interior (klein '' S.domain)
    rwa [preimage_interior_klein_image]
  have h₁ : klein ⁻¹' closure (interior V) = closure (interior S.domain) := by
    rw [klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage continuous_klein,
      preimage_interior_klein_image]
  have h₂ : klein ⁻¹' closure V = S.domain := by
    rw [klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage continuous_klein,
      show klein ⁻¹' V = S.domain from Set.preimage_image_eq _ klein_injective,
      S.domain_closed.closure_eq]
  rw [← h₁, hV.closure_interior_eq_closure_of_nonempty_interior hVi, h₂]

/-- The original local isometry between quotient points is realized by one
isometry of the actual upper half-plane on a neighborhood of any source
point, including a genuine boundary point. -/
theorem local_ambient_lift_isometry (S : QuotientSurface.{u}) (A : QuotientSurface.{v})
    (p : S.Point → A.Point) (hLocal : ∀ q, ∃ r : ℝ, 0 < r ∧ IsometryOn p (ball q r))
    (hInterior : (interior S.domain).Nonempty) {x y : ℍ}
    (hx : x ∈ S.domain) (hy : y ∈ interior A.domain) (hxy : p (S.project x) = A.project y) :
    ∃ (r : ℝ) (E : ℍ ≃ᵢ ℍ), 0 < r ∧ E x = y ∧
      EqOn (A.project ∘ E) (p ∘ S.project) (ball x r ∩ S.domain) := by
  obtain ⟨rS, hrS, hS⟩ := S.exists_project_isometry_on_domain_ball x
  obtain ⟨rP, hrP, hP⟩ := hLocal (S.project x)
  obtain ⟨rA, hrA, _, hA, _⟩ := A.local_area y hy
  let r := min rS (min rP rA)
  have hr : 0 < r := lt_min hrS (lt_min hrP hrA)
  have hRS : r ≤ rS := min_le_left _ _
  have hRP : r ≤ rP := (min_le_right _ _).trans (min_le_left _ _)
  have hRA : r ≤ rA := (min_le_right _ _).trans (min_le_right _ _)
  let T : Set ℍ := ball x r ∩ S.domain
  have hProj (z : T) : S.project z.val ∈ ball (S.project x) rP :=
    (S.project_dist_le_on_domain z.property.2 hx).trans_lt ((mem_ball.mp z.property.1).trans_le hRP)
  have hLift (z : T) : ∃ w ∈ ball y rA, A.project w = p (S.project z.val) := by
    have hz : p (S.project z.val) ∈ ball (A.project y) rA := by
      change dist (p (S.project z.val)) (A.project y) < rA
      rw [← hxy, hP _ (hProj z) _ (mem_ball_self hrP)]
      exact (S.project_dist_le_on_domain z.property.2 hx).trans_lt ((mem_ball.mp z.property.1).trans_le hRA)
    rw [← A.project_image_domain_ball (interior_subset hy)] at hz
    obtain ⟨w,hw,he⟩ := hz
    exact ⟨w,hw.1,he⟩
  let f (z : T) : ℍ := (hLift z).choose
  have hf (z : T) : f z ∈ ball y rA ∧ A.project (f z) = p (S.project z.val) :=
    (hLift z).choose_spec
  have hfIso : Isometry f := Isometry.of_dist_eq fun z w => by
    rw [← hA _ (hf z).1 _ (hf w).1, (hf z).2, (hf w).2,
      hP _ (hProj z) _ (hProj w)]
    exact hS z.val ⟨ball_subset_ball hRS z.property.1,z.property.2⟩
      w.val ⟨ball_subset_ball hRS w.property.1,w.property.2⟩
  let V : Set ℍ := ball x r ∩ interior S.domain
  have hV : IsOpen V := isOpen_ball.inter isOpen_interior
  have hSub : V ⊆ T := fun _ h => ⟨h.1, interior_subset h.2⟩
  have hx' : x ∈ closure (interior S.domain) := (interior_isDenseIn_domain S hInterior).symm ▸ hx
  obtain ⟨w, hw, hwDist⟩ := Metric.mem_closure_iff.mp hx' r hr
  have hNonV : V.Nonempty := ⟨w, by rw [dist_comm] at hwDist; exact ⟨hwDist,hw⟩⟩
  let fV (z : V) := f ⟨z.val, hSub z.property⟩
  have hIsoV : Isometry fV := Isometry.of_dist_eq fun z w => hfIso.dist_eq _ _
  obtain ⟨E, hE⟩ := hyperbolic_isometry_extends_open hV fV hIsoV
  have hAll (z : T) : E z.val = f z := by
    apply eq_of_dist_eq_on_open (E.toHomeomorph.isOpenMap V hV) (hNonV.image E)
    rintro _ ⟨v,hv,rfl⟩
    have he := hE ⟨v,hv⟩
    change E v = f ⟨v,hSub hv⟩ at he
    change dist (E z.val) (E v) = dist (f z) (E v)
    rw [E.isometry.dist_eq, he, hfIso.dist_eq]
    rfl
  let xT : T := ⟨x,mem_ball_self hr,hx⟩
  have hxE : E x = y := by
    rw [show E x = f xT from hAll xT]
    apply dist_eq_zero.mp
    rw [← hA _ (hf xT).1 _ (mem_ball_self hrA), (hf xT).2]
    exact dist_eq_zero.mpr hxy
  exact ⟨r,E,hr,hxE,fun z hz => by
    change A.project (E z) = p (S.project z)
    rw [hAll (⟨z,hz⟩ : T)]
    exact (hf ⟨z,hz⟩).2⟩

end WP.External.HyperbolicPacking.QuotientSurface
