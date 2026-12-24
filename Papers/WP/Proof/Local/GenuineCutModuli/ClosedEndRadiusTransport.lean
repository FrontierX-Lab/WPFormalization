import Papers.WP.Proof.Topology.ClosedCylinderEndNeighborhoods

/-! The literal product extension over a named closed end retains its
original radius, and compact corrections only affect bounded radii. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function

namespace WP.Topology.ClosedCylinderEnds

variable {X Y Z ι ι' ι'' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K : Set X} {L : Set Y} {M : Set Z}
  {A : ι → Type*} {B : ι' → Type*} {C : ι'' → Type*}
  [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] [∀ i, TopologicalSpace (C i)]
  (S : ClosedCylinderEnds K A) (T : ClosedCylinderEnds L B) (U : ClosedCylinderEnds M C)

/-- The exact radius in a closed cylindrical neighbourhood is read in
its original chart, with the prescribed label in the target. -/
def MapsRadius (e : ι → ι') (f : X → Y) : Prop :=
  ∀ i (x : S.ends i), ∃ y : T.ends (e i), y.val = f x.val ∧ ((T.chart (e i)) y).1 = ((S.chart i) x).1

/-- Each actual cylindrical extension uses its original radial factor. -/
theorem mapsRadius_of_extendAngle (e : ι ≃ ι') (θ : ∀ i, A i ≃ₜ B (e i)) (f : X → Y)
    (hf : ∀ i (x : S.ends i), f x.val = (S.extendAngle (T.reindex e) θ i x).val) :
    S.MapsRadius T e f := by
  intro i x
  let y := S.extendAngle (T.reindex e) θ i x
  refine ⟨y,(hf i x).symm,?_⟩
  change (((T.chart (e i)) ((T.chart (e i)).symm
    (((S.chart i) x).1, θ i ((S.chart i) x).2))).1) = ((S.chart i) x).1
  rw [Homeomorph.apply_symm_apply]

/-- Literal radial matching composes through intermediate closed ends. -/
theorem MapsRadius.comp {e : ι → ι'} {e' : ι' → ι''} {f : X → Y} {g : Y → Z}
    (hf : S.MapsRadius T e f) (hg : T.MapsRadius U e' g) :
    S.MapsRadius U (e' ∘ e) (g ∘ f) := by
  intro i x
  obtain ⟨y,hy,hyr⟩ := hf i x
  obtain ⟨z,hz,hzr⟩ := hg (e i) y
  exact ⟨z,hz.trans (congrArg g hy),hzr.trans hyr⟩

/-- If a homeomorphism carries each full original closed end onto its
mate, its inverse retains the same actual radii. -/
theorem MapsRadius.symm (e : ι ≃ ι') (f : X ≃ₜ Y) (hf : S.MapsRadius T e f)
    (hImage : ∀ i, f '' S.ends i = T.ends (e i)) : T.MapsRadius S e.symm f.symm := by
  intro i y
  obtain ⟨j,rfl⟩ := e.surjective i
  have hy : y.val ∈ f '' S.ends j :=
    Eq.mpr (congrArg (fun E : Set Y => y.val ∈ E) (hImage j)) y.property
  obtain ⟨x,hx,hxy⟩ := hy
  obtain ⟨z,hz,hzr⟩ := hf j ⟨x,hx⟩
  have he : z = y := Subtype.ext (hz.trans hxy)
  subst z
  have hRev : x = f.symm y.val := f.injective (hxy.trans (f.apply_symm_apply y.val).symm)
  have hj : e.symm (e j) = j := e.symm_apply_apply j
  refine ⟨⟨x,hj.symm ▸ hx⟩,hRev,?_⟩
  generalize e.symm (e j) = k at hj ⊢
  cases hj
  exact hzr.symm

/-- Changing a map on a compact region cannot alter the radius of a
sufficiently deep point in any prescribed original closed end. -/
theorem MapsRadius.eventually_of_compact_change (e : ι → ι') (f g : X → Y)
    (hf : S.MapsRadius T e f) (E : Set X) (hE : IsCompact E) (hfg : EqOn f g Eᶜ) :
    ∀ i, ∃ R : ℝ, ∀ (x : S.ends i), R ≤ ((S.chart i) x).1.val →
      ∃ y : T.ends (e i), y.val = g x.val ∧ ((T.chart (e i)) y).1 = ((S.chart i) x).1 := by
  intro i
  obtain ⟨R,hR⟩ := S.eventually_avoids_compact i E hE
  refine ⟨R,fun x hx => ?_⟩
  obtain ⟨y,hy,hr⟩ := hf i x
  exact ⟨y,hy.trans (hfg (hR x hx)),hr⟩

end WP.Topology.ClosedCylinderEnds
