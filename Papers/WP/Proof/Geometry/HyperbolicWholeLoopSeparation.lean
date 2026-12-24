import Papers.WP.Proof.Geometry.HyperbolicWholeLoopLift

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Filter
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.PeriodicPathLift

namespace WP.Geometry.HyperbolicModel.FreeLoops

variable (Γ : Subgroup SL(2, ℝ))

/-- Disjoint traces of two original loops give disjoint whole real lifts,
with no simplicity or extra geometric separation assumption upstairs. -/
theorem wholeLifts_disjoint (f g : ClosedLoop (OrbitSurface Γ))
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    (γ δ : Γ) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hδ : H 1 = (δ : SL(2, ℝ)) • H 0) (hd : Disjoint f.trace g.trace) :
    Disjoint (Set.range (wholeLift Γ F γ hγ)) (Set.range (wholeLift Γ H δ hδ)) :=
  periodicExtensions_disjoint_of_original_traces (deckHomeomorph Γ γ) (deckHomeomorph Γ δ)
    F H hγ hδ (OrbitSurface.projection Γ)
    (OrbitSurface.projection_smul Γ γ) (OrbitSurface.projection_smul Γ δ) f g hF hH hd

/-- Two deck translates of the whole lift of the same original simple loop
can intersect only when the translating deck element is an actual integer
power of that loop's endpoint. The conclusion is derived from the original
half-open simple parametrization and actual free action. -/
theorem wholeLift_intersection_deck_power [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (b : Γ) (s t : ℝ)
    (he : wholeLift Γ F γ hγ s = (b : SL(2, ℝ)) • wholeLift Γ F γ hγ t) :
    ∃ n : ℤ, b = γ ^ n := by
  have hs := periodicExtension_projection (deckHomeomorph Γ γ) F hγ
    (OrbitSurface.projection Γ) (OrbitSurface.projection_smul Γ γ) s
  have ht := periodicExtension_projection (deckHomeomorph Γ γ) F hγ
    (OrbitSurface.projection Γ) (OrbitSurface.projection_smul Γ γ) t
  have hproj : OrbitSurface.projection Γ (wholeLift Γ F γ hγ s) =
      OrbitSurface.projection Γ (wholeLift Γ F γ hγ t) :=
    (congrArg (OrbitSurface.projection Γ) he).trans
      (OrbitSurface.projection_smul Γ b (wholeLift Γ F γ hγ t))
  change OrbitSurface.projection Γ (periodicExtension _ _ _ s) =
    OrbitSurface.projection Γ (periodicExtension _ _ _ t) at hproj
  rw [hs, ht, hF, hF] at hproj
  have hfrac : fractionParameter s = fractionParameter t :=
    hsimple (fractionParameter_mem_Ico s) (fractionParameter_mem_Ico t) hproj
  change ((deckHomeomorph Γ γ) ^ Int.floor s) (F (fractionParameter s)) =
    (b : SL(2, ℝ)) • ((deckHomeomorph Γ γ) ^ Int.floor t) (F (fractionParameter t)) at he
  rw [hfrac, ← map_zpow, ← map_zpow] at he
  have hgroup : γ ^ Int.floor s = b * γ ^ Int.floor t := by
    apply IsCancelSMul.right_cancel _ _ (F (fractionParameter t))
    rw [mul_smul]
    exact he
  refine ⟨Int.floor s - Int.floor t, ?_⟩
  calc
    b = γ ^ Int.floor s * (γ ^ Int.floor t)⁻¹ := by rw [hgroup]; group
    _ = γ ^ (Int.floor s - Int.floor t) := (zpow_sub γ _ _).symm

end WP.Geometry.HyperbolicModel.FreeLoops
