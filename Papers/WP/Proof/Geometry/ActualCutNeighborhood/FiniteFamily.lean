import Papers.WP.Proof.Geometry.ActualCutNeighborhood.BoundaryOrbit

/-! A finite family is represented by the actual disjoint union of its
intrinsic neighborhoods. Its injectivity is exactly the two desired local
properties; no availability is postulated, including when the family is empty. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CutNeighborhood
open Set Metric WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ]

/-- Keep the original component index even for repeated equal waist lengths. -/
def jointNeighborhoodProjection {k : ℕ} (F : Fin k → Finset (Classes.Primitive Δ))
    (z : Fin k → ℍ) (R : Fin k → ℝ) :
    ((i : Fin k) × coreNeighborhood Δ (F i) (z i) (R i)) → OrbitSurface Δ :=
  fun p => FiniteCut.ambientMap Δ (F p.1) (z p.1) p.2.val

theorem joint_projection_injective_iff {k : ℕ}
    (F : Fin k → Finset (Classes.Primitive Δ)) (z : Fin k → ℍ) (R : Fin k → ℝ) :
    Function.Injective (jointNeighborhoodProjection Δ F z R) ↔
      (∀ i, InjOn (FiniteCut.ambientMap Δ (F i) (z i))
        (coreNeighborhood Δ (F i) (z i) (R i))) ∧
      Pairwise (fun i j => Disjoint
        (FiniteCut.ambientMap Δ (F i) (z i) '' coreNeighborhood Δ (F i) (z i) (R i))
        (FiniteCut.ambientMap Δ (F j) (z j) '' coreNeighborhood Δ (F j) (z j) (R j))) := by
  constructor
  · intro hinj
    constructor
    · intro i x hx y hy he
      have hh := @hinj ⟨i,⟨x,hx⟩⟩ ⟨i,⟨y,hy⟩⟩ he
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hh).2)
    · intro i j hij
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      have hh := @hinj ⟨i,⟨x,hx⟩⟩ ⟨j,⟨y,hy⟩⟩ he.symm
      exact hij (congrArg Sigma.fst hh)
  · rintro ⟨hinj,hdis⟩ ⟨i,x⟩ ⟨j,y⟩ he
    by_cases hij : i=j
    · subst j
      have hxy : x.val=y.val := hinj i x.property y.property he
      exact congrArg (Sigma.mk i) (Subtype.ext hxy)
    · exact False.elim ((Set.disjoint_left.mp (hdis hij))
        ⟨x.val,x.property,rfl⟩ ⟨y.val,y.property,he.symm⟩)

theorem empty_family_joint_projection_injective
    (F : Fin 0 → Finset (Classes.Primitive Δ)) (z : Fin 0 → ℍ) (R : Fin 0 → ℝ) :
    Function.Injective (jointNeighborhoodProjection Δ F z R) := by
  rintro ⟨i,_⟩
  exact Fin.elim0 i

end WP.V5.Stage1.CutNeighborhood
