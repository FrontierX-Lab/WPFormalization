import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy
import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Papers.WP.Proof.Geometry.MargulisFrame

/-! A noncyclic ambient deck image is witnessed by two genuine compact based loops. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots WP.V5.Stage1.CyclicFaces

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A commuting subgroup of the same free discrete hyperbolic deck group is
cyclic, using its actual hyperbolic or parabolic centralizer. -/
theorem actual_commuting_deck_subgroup_isCyclic (H : Subgroup Γ)
    (h : ∀ a b : H, Commute (a : Γ) (b : Γ)) : IsCyclic H := by
  classical
  by_cases hOne : ∀ a : H, (a : Γ) = 1
  · have hBot : H = ⊥ := eq_bot_iff.mpr fun b hb => Subgroup.mem_bot.mpr (hOne ⟨b,hb⟩)
    rw [hBot]
    infer_instance
  push_neg at hOne
  obtain ⟨a,ha⟩ := hOne
  have hCentral : ∃ c : Γ, ∀ b : Γ, Commute b a.val → b ∈ Subgroup.zpowers c := by
    rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ (a.val : SL(2, ℝ)) a.val.property) with hHyp | hPar
    · obtain ⟨c,_,_,_,_,_,_,hc⟩ := exists_primitive_root_with_centralizer Γ a.val hHyp
      refine ⟨c,fun b hb => ?_⟩
      obtain ⟨n,hn⟩ := (hc b).mp hb
      exact Subgroup.mem_zpowers_iff.mpr ⟨n,hn.symm⟩
    · obtain ⟨c,_,_,_,_,_,hc⟩ := exists_actual_parabolic_root Γ a.val ha hPar.symm
      refine ⟨c,fun b hb => ?_⟩
      obtain ⟨n,hn⟩ := (hc b).mp hb
      exact Subgroup.mem_zpowers_iff.mpr ⟨n,hn.symm⟩
  obtain ⟨c,hc⟩ := hCentral
  have hSub : H ≤ Subgroup.zpowers c := fun b hb => hc b (h ⟨b,hb⟩ a)
  exact Subgroup.isCyclic_of_le hSub

/-- Noncyclicity in the original ambient fundamental group can be tested on
the compact union of two projected paths through the real universal cover. -/
theorem actual_noncyclic_region_has_compact_noncyclic_subset
    (U : Set (OrbitSurface Γ)) (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U)
    (hNot : ¬IsCyclic (subregionDeckGroup Γ U x hx)) :
    ∃ (K : Set (OrbitSurface Γ)) (hxK : OrbitSurface.projection Γ x ∈ K),
      IsCompact K ∧ IsConnected K ∧ K ⊆ U ∧ ¬IsCyclic (subregionDeckGroup Γ K x hxK) := by
  classical
  let H := subregionDeckGroup Γ U x hx
  have hPair : ∃ a b : H, ¬Commute (a : Γ) (b : Γ) := by
    by_contra! h
    exact hNot (actual_commuting_deck_subgroup_isCyclic Γ H h)
  obtain ⟨a,b,hab⟩ := hPair
  obtain ⟨fa,hfa⟩ := (mem_subregionDeckGroup_iff_joinedIn Γ U x hx a.val).mp a.property
  obtain ⟨fb,hfb⟩ := (mem_subregionDeckGroup_iff_joinedIn Γ U x hx b.val).mp b.property
  let pa := OrbitSurface.projection Γ ∘ fa
  let pb := OrbitSurface.projection Γ ∘ fb
  let K := range pa ∪ range pb
  have hap : Continuous pa := (OrbitSurface.continuous_projection Γ).comp fa.continuous
  have hbp : Continuous pb := (OrbitSurface.continuous_projection Γ).comp fb.continuous
  have hpa : OrbitSurface.projection Γ x ∈ range pa := ⟨0,by simp [pa]⟩
  have hpb : OrbitSurface.projection Γ x ∈ range pb := ⟨0,by simp [pb]⟩
  have hxK : OrbitSurface.projection Γ x ∈ K := Or.inl hpa
  refine ⟨K,hxK,(isCompact_range hap).union (isCompact_range hbp), ?_, ?_, ?_⟩
  · exact IsConnected.union ⟨_,hpa,hpb⟩ (isConnected_range hap) (isConnected_range hbp)
  · rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · exact hfa t
    · exact hfb t
  · intro hCyclic
    let H' := subregionDeckGroup Γ K x hxK
    let : IsCyclic H' := hCyclic
    let : CommGroup H' := IsCyclic.commGroup
    let a' : H' := ⟨a.val, (mem_subregionDeckGroup_iff_joinedIn Γ K x hxK _).mpr
      ⟨fa,fun t => Or.inl (mem_range_self (f := pa) t)⟩⟩
    let b' : H' := ⟨b.val, (mem_subregionDeckGroup_iff_joinedIn Γ K x hxK _).mpr
      ⟨fb,fun t => Or.inr (mem_range_self (f := pb) t)⟩⟩
    exact hab (congrArg Subtype.val (mul_comm a' b'))

end WP.V5.Spectral.Classical
