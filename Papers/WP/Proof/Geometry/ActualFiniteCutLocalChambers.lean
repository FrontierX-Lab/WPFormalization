import Papers.WP.Proof.Geometry.ActualFiniteCutCuspTails
import Mathlib.Topology.Compactness.LocallyFinite

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- A finite actual connected cover of an open neighbourhood meets only finitely
many distinct closures of components of the original set, not finitely many labels. -/
lemma finite_component_closures_of_local_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (s V : Set X) (hV : IsOpen V) (A : ι → Set X)
    (hpre : ∀ i, IsPreconnected (A i)) (hsub : ∀ i, A i ⊆ s)
    (hcover : V ∩ s ⊆ ⋃ i, A i) :
    {D : Set X | ∃ y ∈ s, D = connectedComponentIn s y ∧ (closure D ∩ V).Nonempty}.Finite := by
  classical
  let g : ι → Set X := fun i => if h : (A i).Nonempty then
    connectedComponentIn s h.choose else ∅
  apply (finite_range g).subset
  rintro D ⟨y, hy, rfl, x, hx, hxV⟩
  obtain ⟨u, huV, huD⟩ := mem_closure_iff.mp hx V hV hxV
  obtain ⟨i, hui⟩ := mem_iUnion.mp (hcover ⟨huV, connectedComponentIn_subset s y huD⟩)
  have hi : (A i).Nonempty := ⟨u, hui⟩
  have hAi : A i ⊆ connectedComponentIn s y := by
    have hh := (hpre i).subset_connectedComponentIn hui (hsub i)
    rwa [← connectedComponentIn_eq huD] at hh
  refine ⟨i, ?_⟩
  dsimp only [g]
  rw [dite_eq_left hi]
  exact (connectedComponentIn_eq (hAi hi.choose_spec)).symm

variable (Δ : Subgroup SL(2, ℝ))

/-- Distinct actual open components, with their real carrier set as the index. -/
def ActualCutComponent (F : Finset (Classes.Primitive Δ)) : Type :=
  {D : Set ℍ | ∃ z ∈ cutOpen Δ F, D = cutComponent Δ F z}

variable [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Off the cut there is one real connected local chamber; on the cut the true
unique-line germ gives two real connected strict half-balls. Both cover every local point. -/
theorem exists_local_cut_chamber_cover (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (x : ℍ) :
    ∃ (V : Set ℍ) (A : Bool → Set ℍ), IsOpen V ∧ x ∈ V ∧
      (∀ i, IsPreconnected (A i)) ∧ (∀ i, A i ⊆ cutOpen Δ F) ∧
      V ∩ cutOpen Δ F ⊆ ⋃ i, A i := by
  classical
  by_cases hx : x ∈ upstairsCut Δ F
  · obtain ⟨c, γ, R, _, hR, hgerm⟩ := cut_normalized_line_germ Δ F hs hd x hx
    have hopen := klein_chart_openEmbedding.isOpenMap (ball x R) isOpen_ball
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (hopen.mem_nhds ⟨x, mem_ball_self hR, rfl⟩)
    let f := boundaryAxisAffine (liftFrame Δ c γ)
    let B : Bool → Set ℂ := fun i => if i then
      ball (klein x) r ∩ {w | 0 < f w} else ball (klein x) r ∩ {w | f w < 0}
    let A : Bool → Set ℍ := fun i => klein ⁻¹' B i
    have hBr (i : Bool) : B i ⊆ range klein := by
      intro w hw
      have hb : w ∈ ball (klein x) r := by cases i <;> exact hw.1
      exact image_subset_range _ _ (hball hb)
    have hpc (i : Bool) : IsPreconnected (A i) := by
      have hcv : Convex ℝ (B i) := by
        cases i
        · exact (convex_ball _ _).inter
            ((convex_Iio (0 : ℝ)).affine_preimage f.toAffineMap)
        · exact (convex_ball _ _).inter
            ((convex_Ioi (0 : ℝ)).affine_preimage f.toAffineMap)
      exact hcv.isPreconnected.preimage_of_isOpenMap klein_injective
        klein_chart_openEmbedding.isOpenMap (hBr i)
    have hsub (i : Bool) : A i ⊆ cutOpen Δ F := by
      intro y hy hycut
      have hyball : klein y ∈ ball (klein x) r := by cases i <;> exact hy.1
      obtain ⟨v, hv, hve⟩ := hball hyball
      have hvy : v = y := klein_injective hve
      subst v
      have hyline := (hgerm.subset ⟨hv, hycut⟩).2
      have hfzero : f (klein y) = 0 := (boundaryAxisAffine_zero_iff _ y).mpr hyline
      cases i
      · exact (ne_of_lt hy.2) hfzero
      · exact (ne_of_gt hy.2) hfzero
    refine ⟨klein ⁻¹' ball (klein x) r, A, isOpen_ball.preimage continuous_klein,
      mem_ball_self hr, hpc, hsub, ?_⟩
    rintro y ⟨hyV, hycut⟩
    have hfn : f (klein y) ≠ 0 := by
      intro hfzero
      obtain ⟨v, hv, hve⟩ := hball hyV
      have hvy : v = y := klein_injective hve
      subst v
      exact hycut ((hgerm.symm.subset ⟨hv,
        (boundaryAxisAffine_zero_iff _ y).mp hfzero⟩).2)
    rcases lt_or_gt_of_ne hfn with hneg | hpos
    · exact mem_iUnion.mpr ⟨false, hyV, hneg⟩
    · exact mem_iUnion.mpr ⟨true, hyV, hpos⟩
  · have hxopen : x ∈ cutOpen Δ F := hx
    have hopen := klein_chart_openEmbedding.isOpenMap (cutOpen Δ F)
      (upstairsCut_closed Δ F).isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (hopen.mem_nhds ⟨x, hxopen, rfl⟩)
    let V := klein ⁻¹' ball (klein x) r
    have hVr : ball (klein x) r ⊆ range klein := fun _ hw => image_subset_range _ _ (hball hw)
    have hpre : IsPreconnected V := (convex_ball (klein x) r).isPreconnected.preimage_of_isOpenMap
      klein_injective klein_chart_openEmbedding.isOpenMap hVr
    have hsub : V ⊆ cutOpen Δ F := by
      intro y hy
      obtain ⟨v, hv, he⟩ := hball hy
      exact klein_injective he ▸ hv
    exact ⟨V, fun _ => V, isOpen_ball.preimage continuous_klein, mem_ball_self hr,
      fun _ => hpre, fun _ => hsub, fun y hy => mem_iUnion.mpr ⟨false, hy.1⟩⟩

/-- Local finiteness of all distinct genuine component closures, including both
sides of every original cut, not only the currently chosen component. -/
theorem closedCutComponents_locallyFinite (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d)) :
    LocallyFinite (fun D : ActualCutComponent Δ F => closure D.val) := by
  intro x
  obtain ⟨V, A, hV, hxV, hpre, hsub, hcover⟩ := exists_local_cut_chamber_cover Δ F hs hd x
  refine ⟨V, hV.mem_nhds hxV, ?_⟩
  have hf := finite_component_closures_of_local_cover (cutOpen Δ F) V hV A hpre hsub hcover
  have hp := hf.preimage (f := fun D : ActualCutComponent Δ F => D.val)
    Subtype.val_injective.injOn
  apply hp.subset
  intro D hD
  obtain ⟨y, hy, he⟩ := D.property
  exact ⟨y, hy, he, hD⟩

/-- A compact lift meets only finitely many distinct closed actual chambers. -/
theorem finite_closedCutComponents_meeting_compact (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (K : Set ℍ) (hK : IsCompact K) :
    {D : ActualCutComponent Δ F | (closure D.val ∩ K).Nonempty}.Finite :=
  (closedCutComponents_locallyFinite Δ F hs hd).finite_nonempty_inter_compact hK

end WP.Geometry.HyperbolicModel.FiniteCut
