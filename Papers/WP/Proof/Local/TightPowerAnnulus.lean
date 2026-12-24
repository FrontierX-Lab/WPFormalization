import Papers.WP.Proof.Geometry.HyperbolicSimplePrimitive

/-! A curve wrapping a nontrivial power must meet itself on the cyclic cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.V5.GenuineChildCut.TightFill
open WP.Geometry.HyperbolicModel WP.External.ShortLoopStraighteningGeometry

theorem annulus (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : Γ) (k : ℕ) (hk : 2 ≤ k) (f : C(unitInterval, ℍ))
    (hf : f 1 = (a : SL(2, ℝ)) ^ k • f 0)
    (ht : 2 < |Matrix.trace ((a : SL(2, ℝ)) ^ k).val|) :
    ∃ s ∈ Ico (0 : unitInterval) 1, ∃ t ∈ Ico (0 : unitInterval) 1, s ≠ t ∧
      ∃ j : ℤ, (a : SL(2, ℝ)) ^ j • f s = f t := by
  let K := Subgroup.zpowers (a : SL(2, ℝ))
  have hK : K ≤ Γ := Subgroup.zpowers_le.mpr a.property
  let _ := SubgroupLoops.discrete_of_le K Γ hK
  let _ := SubgroupLoops.free_of_le K Γ hK
  let d : K := ⟨a, Subgroup.mem_zpowers _⟩
  let b := d ^ k
  have he : (b : SL(2, ℝ)) = (a : SL(2, ℝ)) ^ k := Subgroup.coe_pow K d k
  have hb : f 1 = (b : SL(2, ℝ)) • f 0 := by rw [he, hf]
  let p := SubgroupLoops.projectedLoop K f b hb
  by_contra h
  have hs : p.Simple := by
    intro s h₁ t h₂ eq
    by_contra hn
    obtain ⟨u,hu⟩ := (OrbitSurface.projection_eq_iff K (f s) (f t)).mp eq
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp u.property
    exact h ⟨s,h₁,t,h₂,hn,j,by rw [hj]; exact hu⟩
  exact FreeLoops.primitive_of_simple_hyperbolic_lift K p hs f (fun _ => rfl) b hb
    (by rw [he]; exact ht) d k hk rfl

end WP.V5.GenuineChildCut.TightFill
