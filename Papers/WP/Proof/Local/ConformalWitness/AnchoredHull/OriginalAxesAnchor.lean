import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalAxesHull
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates

/-! Fixed actual generator loops anchor the corresponding axial hull in
the same universal cover of every competing original domain. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)

local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "π" => OrbitSurface.projection l.group

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Every finitely generated fixed subgroup of the original deck group
has a compact connected anchor of true based loops. Every original
domain covering the anchor contains its entire axial hull, and the
projected hull inclusion holds on the literal quotient. -/
theorem exists_compact_original_axes_generator_anchor
    (x : ℍ) (Λ : Subgroup PSL2) (hΛ : Λ ≤ Γ) (hFG : Λ.FG) :
    ∃ T : Set (OrbitSurface l.group), IsCompact T ∧ π x ∈ T ∧ IsConnected T ∧
      ∀ Ω : Set (OrbitSurface l.group), T ⊆ Ω →
        Λ ≤ originalDomainPSLGroup Γ l Ω x ∧
        π '' CoreCover.coreDomain Λ ⊆
          π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l Ω x) := by
  classical
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  obtain ⟨A,hA,hFin⟩ := (Subgroup.fg_iff Λ).mp hFG
  have hIn (a : A) : (a : PSL2) ∈ Γ :=
    hΛ (hA ▸ Subgroup.subset_closure a.property)
  let g (a : A) : Γ := ⟨a.val,hIn a⟩
  let f (a : A) : Path x ((l.equivalence.symm (g a)) • x) :=
    PathConnectedSpace.somePath _ _
  let R (a : A) := range (π ∘ f a)
  let T := {π x} ∪ ⋃ a : A, R a
  let : Finite A := hFin.to_subtype
  have hRcomp (a : A) : IsCompact (R a) :=
    isCompact_range ((OrbitSurface.continuous_projection l.group).comp (f a).continuous)
  have hRconn (a : A) : IsConnected (R a) :=
    isConnected_range ((OrbitSurface.continuous_projection l.group).comp (f a).continuous)
  have hRmem (a : A) : π x ∈ R a := ⟨0,congrArg π (f a).source⟩
  have hTconn : IsConnected T := by
    have hEq : T = ⋃ j : Option A, Option.elim j {π x} R := by
      ext q
      constructor
      · rintro (hq | hq)
        · exact mem_iUnion.mpr ⟨none,hq⟩
        · obtain ⟨a,ha⟩ := mem_iUnion.mp hq
          exact mem_iUnion.mpr ⟨some a,ha⟩
      · intro hq
        obtain ⟨j,hj⟩ := mem_iUnion.mp hq
        cases j with
        | none => exact Or.inl hj
        | some a => exact Or.inr (mem_iUnion.mpr ⟨a,hj⟩)
    rw [hEq]
    refine ⟨⟨π x,mem_iUnion.mpr ⟨none,mem_singleton _⟩⟩,?_⟩
    apply isPreconnected_iUnion
    · refine ⟨π x,mem_iInter.mpr ?_⟩
      rintro (_ | a)
      · exact mem_singleton _
      · exact hRmem a
    · rintro (_ | a)
      · exact isConnected_singleton.isPreconnected
      · exact (hRconn a).isPreconnected
  refine ⟨T,isCompact_singleton.union (isCompact_iUnion hRcomp),
    Or.inl (mem_singleton _),hTconn,?_⟩
  intro Ω hT
  have hGroup : Λ ≤ originalDomainPSLGroup Γ l Ω x := by
    rw [← hA]
    apply (Subgroup.closure_le _).mpr
    intro a ha
    let A₀ : A := ⟨a,ha⟩
    exact originalDomainPSLGroup_mem_of_based_path Γ l Ω x (g A₀) (f A₀)
      (fun t => hT (Or.inr (mem_iUnion.mpr ⟨A₀,t,rfl⟩)))
  exact ⟨hGroup,image_mono (CoreCover.coreDomain_mono hGroup)⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
