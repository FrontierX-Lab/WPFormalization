import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainHalfAtlas
import Papers.WP.Proof.Topology.Annulus.CirclePrimitive

/-! The old boundary in (X.5) is the actual finite disjoint collection
of original simple loops, with no added circles from filling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive

private theorem standard_loop_simple : standardAddLoop.Simple := by
  intro u hu v hv he
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hu' : u.val ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨u.property.1, by simpa only [zero_add] using (show u.val < (1 : ℝ) from hu.2)⟩
  have hv' : v.val ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨v.property.1, by simpa only [zero_add] using (show v.val < (1 : ℝ) from hv.2)⟩
  have he' := congrArg (AddCircle.equivIco (1 : ℝ) 0) he
  rw [show standardAddLoop.map u = (u.val : AddCircle (1 : ℝ)) from rfl,
    show standardAddLoop.map v = (v.val : AddCircle (1 : ℝ)) from rfl,
    AddCircle.equivIco_coe_eq hu', AddCircle.equivIco_coe_eq hv'] at he'
  exact Subtype.ext (congrArg (fun a : Ico (0 : ℝ) (0+1) => a.val) he')

private theorem standard_loop_surjective : Function.Surjective standardAddLoop.map := by
  intro q
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let t := AddCircle.equivIco (1 : ℝ) 0 q
  have hLast : t.val < 1 := by simpa only [zero_add] using t.property.2
  exact ⟨⟨t.val,t.property.1,hLast.le⟩, AddCircle.coe_equivIco⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (D : Set (OrbitSurface Γ))

/-- The original smooth-domain perimeter is carried by a finite disjoint
family of genuine simple closed loops whose traces are the whole frontier. -/
theorem actual_precompact_smooth_domain_frontier_loops (hD : IsOpen D)
    (hSmooth : HasNativeSmoothBoundary Γ D) (hConn : IsConnected D)
    (hK : IsCompact (closure D)) :
    ∃ b : ℕ, ∃ f : Fin b → ClosedLoop (OrbitSurface Γ),
      (∀ i, (f i).Simple) ∧
      Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
      frontier D = ⋃ i, (f i).trace := by
  obtain ⟨b,⟨e⟩⟩ := actual_precompact_smooth_domain_frontier_circles Γ D hD hSmooth hConn hK
  let F (i : Fin b) (z : AddCircle (1 : ℝ)) : OrbitSurface Γ := (e ⟨i,z⟩).val
  have hF (i : Fin b) : Continuous (F i) :=
    continuous_subtype_val.comp (e.continuous.comp continuous_sigmaMk)
  let f (i : Fin b) := mapLoop ⟨F i,hF i⟩ standardAddLoop
  refine ⟨b,f,?_,?_,?_⟩
  · intro i u hu v hv he
    apply standard_loop_simple hu hv
    have h := e.injective (Subtype.ext he : e ⟨i,standardAddLoop.map u⟩ = e ⟨i,standardAddLoop.map v⟩)
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro i j hij
    rw [Set.disjoint_left]
    rintro p ⟨u,hu⟩ ⟨v,hv⟩
    have he : e ⟨i,standardAddLoop.map u⟩ = e ⟨j,standardAddLoop.map v⟩ :=
      Subtype.ext (hu.trans hv.symm)
    exact hij (congrArg Sigma.fst (e.injective he))
  · ext q
    constructor
    · intro hq
      obtain ⟨⟨i,x⟩,hX⟩ := e.surjective ⟨q,hq⟩
      obtain ⟨t,ht⟩ := standard_loop_surjective x
      refine mem_iUnion.mpr ⟨i,t,?_⟩
      change (e ⟨i,standardAddLoop.map t⟩).val = q
      rw [ht,hX]
    · intro hq
      obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hq
      exact (e ⟨i,standardAddLoop.map t⟩).property

end WP.V5.Local.ConformalWitness.AnchoredHull
