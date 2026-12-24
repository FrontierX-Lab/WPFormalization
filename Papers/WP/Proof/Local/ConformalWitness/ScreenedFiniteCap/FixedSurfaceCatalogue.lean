import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FiniteSideCount

/-! Original actual closed cap domains on one infinite-area surface. The
countable union uses the already proved finite rooted length-distance boxes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- The actual closed finite-area domains bounded by a single primitive
simple geodesic. A finite planar cap belongs to this ambient collection. -/
def fixedSurfaceFiniteWaistDomains : Set (Set (Old l.group)) :=
  {K | ∃ c : Classes.Primitive l.group,
    InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)) ∧
    ∃ x∉Classes.trace l.group c,
      K=closure (connectedComponentIn (Classes.trace l.group c)ᶜ x) ∧
      WP.Geometry.HyperbolicModel.OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c)ᶜ x)≠⊤}

theorem fixedSurfaceFiniteWaistDomains_closed (K : Set (Old l.group))
    (hK : K∈fixedSurfaceFiniteWaistDomains Γ l) : IsClosed K := by
  obtain ⟨_,_,_,_,rfl,_⟩ := hK
  exact isClosed_closure

/-- Closing an actual waist component adds only points of its original
zero-area boundary trace. -/
theorem actual_waist_component_closure_area_eq (c : Classes.Primitive l.group)
    (x : Old l.group) (hx : x∉Classes.trace l.group c) :
    WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
        (closure (connectedComponentIn (Classes.trace l.group c)ᶜ x)) =
      WP.Geometry.HyperbolicModel.OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c)ᶜ x) := by
  let T := Classes.trace l.group c
  let U := connectedComponentIn Tᶜ x
  let z : ↥(Tᶜ) := ⟨x,hx⟩
  have hCl : IsClosed (connectedComponent z) := isClosed_connectedComponent
  obtain ⟨B,hB,hE⟩ : ∃ B : Set (Old l.group),IsClosed B ∧ Subtype.val ⁻¹' B=connectedComponent z :=
    isClosed_induced_iff.mp hCl
  have hU : U=B∩Tᶜ := by
    rw [show U=connectedComponentIn Tᶜ x from rfl,connectedComponentIn_eq_image hx,←hE]
    ext p
    constructor
    · rintro ⟨⟨q,hq⟩,hBq,rfl⟩
      exact ⟨hBq,hq⟩
    · intro hp
      exact ⟨⟨p,hp.2⟩,hp.1,rfl⟩
  have hUB : U⊆B := by rw [hU]; exact inter_subset_left
  have hSub : closure U⊆U∪T := by
    intro p hp
    by_cases hT : p∈T
    · exact Or.inr hT
    · exact Or.inl (hU.symm ▸ ⟨closure_minimal hUB hB hp,hT⟩)
  let μ := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
  have hZero : μ T=0 := by
    have h := actual_primitive_root_fibre_area_le l.group c 0
    simp only [Real.sinh_zero,mul_zero,ENNReal.ofReal_zero] at h
    apply nonpos_iff_eq_zero.mp ((measure_mono ?_).trans h)
    exact fun _ hp => (infDist_zero_of_mem hp).le
  change μ (closure U)=μ U
  apply le_antisymm _ (measure_mono subset_closure)
  exact (measure_mono hSub).trans ((measure_union_le U T).trans_eq (by rw [hZero,add_zero]))

theorem fixedSurfaceFiniteWaistDomains_finite_area (K : Set (Old l.group))
    (hK : K∈fixedSurfaceFiniteWaistDomains Γ l) :
    WP.Geometry.HyperbolicModel.OrbitSurface.area l.group K≠⊤ := by
  obtain ⟨c,_,x,hx,rfl,hFinite⟩ := hK
  rw [actual_waist_component_closure_area_eq Γ l c x hx]
  exact hFinite

/-- The full actual fixed-surface collection is countable. This statement
includes waists and caps anywhere on the infinite surface, independently of
a particular distance screen. -/
theorem fixedSurfaceFiniteWaistDomains_countable (C : QuotientClassicalGeometry)
    (hArea : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ=⊤) : (fixedSurfaceFiniteWaistDomains Γ l).Countable := by
  let S (m : ℕ) := finiteRootedWaistSides Γ l (m:ℝ) m
  have hLocal (m : ℕ) : (S m).Finite := by
    obtain ⟨_,h⟩ := finite_rooted_waist_sides_card_bound C (m:ℝ) m (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact (h Γ l hArea).1
  apply (Set.countable_iUnion (fun m=>(hLocal m).countable.image (fun p=>closure p.2))).mono
  intro K hK
  obtain ⟨c,hSimple,x,hx,rfl,hFinite⟩ := hK
  let u := Classes.representative l.group c
  obtain ⟨m,hm⟩ := exists_nat_gt (max (Classes.length l.group c)
    (quotientDistance Γ (root Γ) (projection Γ (u.axis 0))))
  have hc : c∈nearbyPrimitiveWaists Γ l m m :=
    ⟨((le_max_left _ _).trans_lt hm).le,0,((le_max_right _ _).trans_lt hm).le⟩
  exact mem_iUnion.mpr ⟨m,⟨(c,connectedComponentIn (Classes.trace l.group c)ᶜ x),
    ⟨hc,hSimple,x,hx,rfl,hFinite⟩,rfl⟩⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
