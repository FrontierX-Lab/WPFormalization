import Papers.WP.Proof.Geometry.HyperbolicLocalShortSpectrum
import Papers.WP.Proof.Geometry.HyperbolicMeasure

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ActualSurface

open PrimitiveAxisBridge FreeLoops

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original isometry-image deck group has genuinely finite bounded
orbits, transported from the actual discrete SL action. -/
theorem finite_bounded_deck_image (z : ℍ) (r : ℝ) :
    Set.Finite {δ : DeckGroup Γ | dist z (δ.val z) ≤ r} := by
  have h := (finite_bounded_deck_displacement Γ z r).image (deckEquiv Γ)
  apply h.subset
  intro δ hδ
  obtain ⟨γ, rfl⟩ := (deckEquiv Γ).surjective δ
  exact ⟨γ, hδ, rfl⟩

/-- The exact original sInf-over-deck-group distance formula for the
already constructed quotient metric and the actual isometry-image group. -/
theorem quotient_distance_deck_image (z q : ℍ) :
    dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ q) =
      sInf (Set.range (fun δ : DeckGroup Γ => dist z (δ.val q))) := by
  have he : Set.range (fun δ : DeckGroup Γ => dist z (δ.val q)) =
      (fun w : ℍ => dist z w) '' MulAction.orbit Γ q := by
    ext r
    constructor
    · rintro ⟨δ, rfl⟩
      obtain ⟨γ, rfl⟩ := (deckEquiv Γ).surjective δ
      exact ⟨γ • q, MulAction.mem_orbit_iff.mpr ⟨γ, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.mp hw
      exact ⟨deckEquiv Γ γ, rfl⟩
  rw [OrbitSurface.dist_projection, he]
  have hnonempty : (MulAction.orbit Γ q).Nonempty := ⟨q, MulAction.mem_orbit_self q⟩
  exact ((Metric.isGLB_infDist (x := z) hnonempty).csInf_eq (hnonempty.image _)).symm

/-- The original QuotientSurface is now realized on the same actual orbit
carrier, metric, Borel structure, area, and actual deck isometry image.
The additional premise is precisely finite ACTUAL hyperbolic area, a normal
mathematical surface condition; no original interface field is assumed. -/
def quotientSurface (hfinite : OrbitSurface.area Γ univ ≠ ⊤) : QuotientSurface where
  Point := OrbitSurface Γ
  area := OrbitSurface.area Γ
  finite_area := hfinite
  Γ := DeckGroup Γ
  domain := univ
  domain_nonempty := Set.univ_nonempty
  domain_closed := isClosed_univ
  domain_convex := by
    intro a ha s t hs ht r hr
    exact mem_univ _
  domain_geodesic_boundary := by
    intro z hz
    simp only [frontier_univ, mem_empty_iff_false] at hz
  invariant := fun _ _ _ => mem_univ _
  free := by
    intro δ z he
    obtain ⟨γ, rfl⟩ := (deckEquiv Γ).surjective δ
    have hγ : γ = 1 := IsCancelSMul.eq_one_of_smul he
    rw [hγ, map_one]
  proper_orbit := finite_bounded_deck_image Γ
  orientation_preserving := by
    intro δ
    obtain ⟨γ, rfl⟩ := (deckEquiv Γ).surjective δ
    exact ⟨γ, deckEquiv_apply Γ γ⟩
  project := OrbitSurface.projection Γ
  surjective_on_domain := by
    intro p
    obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective Γ p
    exact ⟨z, mem_univ _, hz⟩
  local_area := by
    intro z hz
    obtain ⟨r, hr, hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
    refine ⟨r, hr, subset_univ _, ?_, ?_⟩
    · intro x hx y hy
      exact hi.dist_eq ⟨x, hx⟩ ⟨y, hy⟩
    · intro A hA hm
      apply OrbitSurface.area_image Γ hm
      intro x hx y hy he
      exact congrArg Subtype.val (hi.injective (a₁ := ⟨x, hA hx⟩) (a₂ := ⟨y, hA hy⟩) he)
  fibers := fun z _ q _ => projection_eq_iff_deck Γ z q
  quotient_distance := fun z _ q _ => quotient_distance_deck_image Γ z q

@[simp] theorem quotientSurface_domain (hfinite : OrbitSurface.area Γ univ ≠ ⊤) :
    (quotientSurface Γ hfinite).domain = univ := rfl

@[simp] theorem quotientSurface_point (hfinite : OrbitSurface.area Γ univ ≠ ⊤) :
    (quotientSurface Γ hfinite).Point = OrbitSurface Γ := rfl

@[simp] theorem quotientSurface_area (hfinite : OrbitSurface.area Γ univ ≠ ⊤) :
    (quotientSurface Γ hfinite).area = OrbitSurface.area Γ := rfl

@[simp] theorem quotientSurface_deck (hfinite : OrbitSurface.area Γ univ ≠ ⊤) :
    (quotientSurface Γ hfinite).Γ = DeckGroup Γ := rfl

@[simp] theorem quotientSurface_project (hfinite : OrbitSurface.area Γ univ ≠ ⊤) :
    (quotientSurface Γ hfinite).project = OrbitSurface.projection Γ := rfl

end WP.Geometry.HyperbolicModel.ActualSurface
