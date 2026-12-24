import Papers.WP.Proof.Geometry.MarkedParabolicPants.ContinuousMarkedAxialPoint
import Papers.WP.Proof.Geometry.MarkedParabolicPants.OpenKleinTriangles
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Papers.WP.Proof.Geometry.KleinHomeomorph

/-! The actual moving core contains an open neighborhood of each original
interior point, witnessed by strict triangles of genuinely moving axis
points and their original convex combinations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Filter Function Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicGaussBonnet

private theorem kleinRange_eq_ball : range klein = ball (0 : ℂ) 1 := by
  ext u
  constructor
  · rintro ⟨z,rfl⟩
    simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z
  · intro hu
    obtain ⟨z,hz⟩ := kleinHomeomorph.surjective ⟨u,hu⟩
    exact ⟨z,congrArg Subtype.val hz⟩

private theorem klein_core_subset_closure (Γ : Subgroup PSL2) :
    klein '' coreDomain Γ ⊆ closure (convexHull ℝ (klein '' axialUnion Γ)) := by
  let H := closure (convexHull ℝ (klein '' axialUnion Γ))
  have hC : Convex ℝ (klein '' (klein ⁻¹' H)) := by
    rw [image_preimage_eq_inter_range,kleinRange_eq_ball]
    exact (convex_convexHull ℝ (klein '' axialUnion Γ)).closure.inter (convex_ball _ _)
  have hM : coreDomain Γ ⊆ klein ⁻¹' H := by
    apply hull_minimal _ _ (isClosed_closure.preimage continuous_klein) (geodesicallyConvex_of_klein_convex _ hC)
    intro z hz
    exact subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hz))
  rintro _ ⟨z,hz,rfl⟩
  exact hM hz

private theorem convexHull_axes_subset_klein_core (Γ : Subgroup PSL2) :
    convexHull ℝ (klein '' axialUnion Γ) ⊆ klein '' coreDomain Γ :=
  convexHull_min (image_mono (hull_contains _)) (convex_klein_image _ (coreDomain_convex Γ))

private theorem local_moving_convex_point {X : Type*} [TopologicalSpace X] {Γ : X → Subgroup PSL2} {s₀ : X}
    (hAxis : ∀ x ∈ axialUnion (Γ s₀), ∃ f : X → ℍ,
      ContinuousAt f s₀ ∧ f s₀ = x ∧ ∀ᶠ s in 𝓝 s₀, f s ∈ axialUnion (Γ s))
    (z : ℂ) (hz : z ∈ convexHull ℝ (klein '' axialUnion (Γ s₀))) :
    ∃ f : X → ℂ, ContinuousAt f s₀ ∧ f s₀ = z ∧
      ∀ᶠ s in 𝓝 s₀, f s ∈ convexHull ℝ (klein '' axialUnion (Γ s)) := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hz
  obtain ⟨T,hT,hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨w,hw,hSum,hz⟩ := Finset.mem_convexHull'.mp hz
  have hM (p : ℂ) (hp : p ∈ T) :
      ∃ f : X → ℂ, ContinuousAt f s₀ ∧ f s₀ = p ∧
        ∀ᶠ s in 𝓝 s₀, f s ∈ klein '' axialUnion (Γ s) := by
    obtain ⟨x,hx,hxp⟩ := hT hp
    obtain ⟨f,hf,h0,hE⟩ := hAxis x hx
    refine ⟨klein ∘ f,continuous_klein.continuousAt.comp hf,?_,?_⟩
    · exact (congrArg klein h0).trans hxp
    · exact hE.mono fun _ hs => mem_image_of_mem _ hs
  choose! f hf h0 hE using hM
  let g (t : X) := ∑ p ∈ T, w p • f p t
  have hTerm (p : ℂ) (hp : p ∈ T) : ContinuousAt (fun t => w p • f p t) s₀ :=
    (continuousAt_const (y := w p)).smul (hf p hp)
  have hg : ContinuousAt g s₀ :=
    tendsto_finsetSum (f := fun p t => w p • f p t) (a := fun p => w p • f p s₀) T hTerm
  have hzero : g s₀ = z := by
    change (∑ p ∈ T, w p • f p s₀) = z
    rw [Finset.sum_congr rfl (fun p hp => by rw [h0 p hp])]
    exact hz
  refine ⟨g,hg,hzero,?_⟩
  filter_upwards [T.eventually_all.mpr hE] with u hu
  have h := Finset.centerMass_mem_convexHull T hw (hSum.symm ▸ zero_lt_one) hu
  simpa only [Finset.centerMass_eq_of_sum_1 _ _ hSum] using h

theorem actual_core_interior_open_near_parameter {X : Type*} [TopologicalSpace X] {Γ : X → Subgroup PSL2} {s₀ : X}
    (hAxis : ∀ x ∈ axialUnion (Γ s₀), ∃ f : X → ℍ,
      ContinuousAt f s₀ ∧ f s₀ = x ∧ ∀ᶠ s in 𝓝 s₀, f s ∈ axialUnion (Γ s))
    {z : ℍ} (hz : z ∈ interior (coreDomain (Γ s₀))) :
    ∀ᶠ p in 𝓝 (s₀,z), (p : X × ℍ).2 ∈ interior (coreDomain (Γ p.1)) := by
  let A := convexHull ℝ (klein '' axialUnion (Γ s₀))
  have hkOpen : IsOpenMap klein :=
    isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hzi : klein z ∈ interior (closure A) := by
    have hOp : IsOpen (klein '' interior (coreDomain (Γ s₀))) := hkOpen _ isOpen_interior
    apply interior_maximal _ hOp (mem_image_of_mem _ hz)
    exact (image_mono interior_subset).trans (klein_core_subset_closure _)
  obtain ⟨t,ht₀,ht₁,ht₂,ht⟩ := insideKleinTriangle_of_interior_closure hzi
  obtain ⟨f₀,hf₀,h₀,hE₀⟩ := local_moving_convex_point hAxis t.1 ht₀
  obtain ⟨f₁,hf₁,h₁,hE₁⟩ := local_moving_convex_point hAxis t.2.1 ht₁
  obtain ⟨f₂,hf₂,h₂,hE₂⟩ := local_moving_convex_point hAxis t.2.2 ht₂
  let m (p : X × ℍ) : ℂ × KleinTriangle := (klein p.2,(f₀ p.1,f₁ p.1,f₂ p.1))
  have hm : ContinuousAt m (s₀,z) :=
    (continuous_klein.continuousAt.comp' continuous_snd.continuousAt).prodMk
      ((hf₀.comp' continuous_fst.continuousAt).prodMk
        ((hf₁.comp' continuous_fst.continuousAt).prodMk (hf₂.comp' continuous_fst.continuousAt)))
  have hgood : ∀ᶠ p in 𝓝 (s₀,z), insideKleinTriangle (klein p.2) (f₀ p.1,f₁ p.1,f₂ p.1) :=
    hm.eventually (insideKleinTriangle_open.mem_nhds (by simpa [m,h₀,h₁,h₂] using ht))
  have hc : Tendsto (Prod.fst : X × ℍ → X) (𝓝 (s₀,z)) (𝓝 s₀) :=
    continuous_fst.continuousAt
  filter_upwards [hgood,hc.eventually hE₀,hc.eventually hE₁,hc.eventually hE₂] with p hp hP₀ hP₁ hP₂
  let C := convexHull ℝ {f₀ p.1,f₁ p.1,f₂ p.1}
  have hC : C ⊆ klein '' coreDomain (Γ p.1) := by
    refine (convexHull_min ?_ (convex_convexHull _ _)).trans (convexHull_axes_subset_klein_core _)
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hP₀
    · exact hP₁
    · exact hP₂
  have hI : klein p.2 ∈ interior C := insideKleinTriangle_mem_interior hp
  have hOp : IsOpen (klein ⁻¹' interior C) := isOpen_interior.preimage continuous_klein
  refine interior_maximal ?_ hOp hI
  intro q hq
  obtain ⟨u,hu,he⟩ := hC (interior_subset hq)
  exact (klein_injective he) ▸ hu

theorem actual_core_interior_open_near_reference {Γ : ℝ → Subgroup PSL2} {s₀ : ℝ}
    (hAxis : ∀ x ∈ axialUnion (Γ s₀), ∃ f : ℝ → ℍ,
      ContinuousAt f s₀ ∧ f s₀ = x ∧ ∀ᶠ s in 𝓝 s₀, f s ∈ axialUnion (Γ s))
    {z : ℍ} (hz : z ∈ interior (coreDomain (Γ s₀))) :
    ∀ᶠ p in 𝓝 (s₀,z), (p : ℝ × ℍ).2 ∈ interior (coreDomain (Γ p.1)) := by
  exact actual_core_interior_open_near_parameter hAxis hz

#print axioms actual_core_interior_open_near_parameter
#print axioms actual_core_interior_open_near_reference

end WP.V5.Stage1.MarkedPantsFamilyProposal
