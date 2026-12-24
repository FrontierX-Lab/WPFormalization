import Papers.WP.Proof.Geometry.HyperbolicCyclicPuncture

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicModel.SubgroupLoops

variable (K Γ : Subgroup SL(2, ℝ)) (hK : K ≤ Γ)

/-- The canonical continuous map between the genuine orbit quotients of a
subgroup and the original group. -/
def inclusion : C(OrbitSurface K, OrbitSurface Γ) where
  toFun := Quotient.lift (OrbitSurface.projection Γ) fun z w h => by
    obtain ⟨k, hk⟩ := (OrbitSurface.projection_eq_iff K z w).mp (Quotient.sound h)
    exact (OrbitSurface.projection_eq_iff Γ z w).mpr ⟨⟨k, hK k.property⟩, hk⟩
  continuous_toFun := (OrbitSurface.continuous_iff K _).mpr
    (OrbitSurface.continuous_projection Γ)

@[simp]
theorem inclusion_projection (z : ℍ) :
    inclusion K Γ hK (OrbitSurface.projection K z) = OrbitSurface.projection Γ z := rfl

include hK in
/-- Subgroups retain the original inherited discrete topology. -/
theorem discrete_of_le [DiscreteTopology Γ] : DiscreteTopology K :=
  (Topology.IsEmbedding.inclusion hK).discreteTopology

include hK in
/-- Freeness is retained by the actual inclusion, with no new action. -/
theorem free_of_le [IsCancelSMul Γ ℍ] : IsCancelSMul K ℍ := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro k z hk
  have he : (⟨(k : SL(2, ℝ)), hK k.property⟩ : Γ) = 1 :=
    IsCancelSMul.eq_one_of_smul hk
  exact Subtype.ext (congrArg (fun g : Γ => (g : SL(2, ℝ))) he)

/-- A concrete lift closes in the subgroup quotient whenever its actual
endpoint transformation belongs to that subgroup. -/
def projectedLoop (F : C(unitInterval, ℍ)) (k : K)
    (hk : F 1 = (k : SL(2, ℝ)) • F 0) : ClosedLoop (OrbitSurface K) where
  map := ⟨OrbitSurface.projection K ∘ F,
    (OrbitSurface.continuous_projection K).comp F.continuous⟩
  closed := by
    change OrbitSurface.projection K (F 0) = OrbitSurface.projection K (F 1)
    rw [hk]
    exact (OrbitSurface.projection_smul K k (F 0)).symm

include hK in
/-- A lift of an actual simple loop is simple, because equality of two lifted
points projects to equality on the original simple loop. -/
theorem projectedLoop_simple (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (k : K) (hk : F 1 = (k : SL(2, ℝ)) • F 0) :
    (projectedLoop K F k hk).Simple := by
  intro s hs t ht he
  apply hf hs ht
  rw [← hF s, ← hF t]
  exact congrArg (inclusion K Γ hK) he

end WP.Geometry.HyperbolicModel.SubgroupLoops
