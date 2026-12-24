import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.NativeDiscrete
import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Geometry.PackingLocalArea

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Joint Set Metric MeasureTheory
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel

/-- A coherent lift is identified with the ORIGINAL source deck isometries. -/
def sourceDeckLiftEquiv (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S)) :
    l.group ≃* S.Γ := l.equivalence.trans (sourceDeckEquiv S)

lemma sourceDeckLiftEquiv_action (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S))
    (a : l.group) (z : ℍ) : (sourceDeckLiftEquiv S l a).val z = (a : SL(2, ℝ)) • z := by
  change (sourceDeckEquiv S (l.equivalence a)).val z = _
  rw [sourceDeckEquiv_action,lift_action]

theorem source_lift_discrete (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S)) :
    DiscreteTopology l.group := by
  let : DiscreteTopology (sourceDeck S) := WP.V5.Stage1.CollarLifted.actual_sourceDeck_discrete S
  exact lift_discrete (sourceDeck S) l

theorem source_lift_free (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S)) :
    IsCancelSMul l.group ℍ := by
  let : IsCancelSMul (sourceDeck S) ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    exact sourceDeck_free S
  exact lift_free (sourceDeck S) l

lemma source_lift_projection_eq_iff (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) (z w : ℍ) :
    S.project z=S.project w ↔ ∃ a : l.group, (a : SL(2, ℝ)) • z=w := by
  rw [S.fibers z (hc ▸ mem_univ _) w (hc ▸ mem_univ _)]
  constructor
  · rintro ⟨δ,hδ⟩
    refine ⟨(sourceDeckLiftEquiv S l).symm δ,?_⟩
    rw [←sourceDeckLiftEquiv_action]
    simpa only [MulEquiv.apply_symm_apply] using hδ
  · rintro ⟨a,ha⟩
    exact ⟨sourceDeckLiftEquiv S l a,(sourceDeckLiftEquiv_action S l a z).trans ha⟩

/-- The quotient map is fixed by its value on every original H² point. -/
def slToSource (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) : OrbitSurface l.group → S.Point :=
  OrbitSurface.descend l.group S.project (by
    intro a z
    exact ((source_lift_projection_eq_iff S hc l z ((a : SL(2, ℝ)) • z)).mpr ⟨a,rfl⟩).symm)

@[simp] theorem slToSource_projection (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) (z : ℍ) :
    slToSource S hc l (OrbitSurface.projection l.group z)=S.project z := rfl

lemma slToSource_bijective (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) : Function.Bijective (slToSource S hc l) := by
  constructor
  · intro x y he
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group x
    obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective l.group y
    exact (OrbitSurface.projection_eq_iff l.group z w).mpr
      ((source_lift_projection_eq_iff S hc l z w).mp he)
  · intro p
    obtain ⟨z,_,rfl⟩ := S.surjective_on_domain p
    exact ⟨OrbitSurface.projection l.group z,rfl⟩

lemma source_lift_distance (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) :
    let := source_lift_discrete S l
    ∀ z w : ℍ, dist (S.project z) (S.project w)=
      dist (OrbitSurface.projection l.group z) (OrbitSurface.projection l.group w) := by
  dsimp only
  let := source_lift_discrete S l
  intro z w
  rw [S.quotient_distance z (hc ▸ mem_univ _) w (hc ▸ mem_univ _),OrbitSurface.dist_projection]
  have hr : (fun q : ℍ => dist z q) '' MulAction.orbit l.group w =
      range (fun δ : S.Γ => dist z (δ.val w)) := by
    ext r
    constructor
    · rintro ⟨q,⟨a,ha⟩,rfl⟩
      refine ⟨sourceDeckLiftEquiv S l a,?_⟩
      change dist z ((sourceDeckLiftEquiv S l a).val w)=dist z q
      rw [sourceDeckLiftEquiv_action]
      exact congrArg (dist z) ha
    · rintro ⟨δ,rfl⟩
      refine ⟨δ.val w,?_,rfl⟩
      apply MulAction.mem_orbit_iff.mpr
      refine ⟨(sourceDeckLiftEquiv S l).symm δ,?_⟩
      change (((sourceDeckLiftEquiv S l).symm δ : l.group) : SL(2, ℝ)) • w=δ.val w
      rw [←sourceDeckLiftEquiv_action]
      simp only [MulEquiv.apply_symm_apply]
  have hi := Metric.isGLB_infDist (x := z)
    (show (MulAction.orbit l.group w).Nonempty from ⟨w,MulAction.mem_orbit_self w⟩)
  rw [hr] at hi
  exact hi.csInf_eq (Set.range_nonempty _)

/-- A canonical actual isometry to the original source, with NO native
QuotientGeometrySpecification or independent area compatibility premise. -/
def sourceIsometry (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) :
    let := source_lift_discrete S l
    OrbitSurface l.group ≃ᵢ S.Point := by
  dsimp only
  let := source_lift_discrete S l
  refine ⟨Equiv.ofBijective (slToSource S hc l) (slToSource_bijective S hc l),
    Isometry.of_dist_eq fun x y => ?_⟩
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group x
  obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective l.group y
  exact source_lift_distance S hc l z w

@[simp] theorem sourceIsometry_projection (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) (z : ℍ) :
    let := source_lift_discrete S l
    sourceIsometry S hc l (OrbitSurface.projection l.group z)=S.project z := rfl

/-- Every original physical axis trace has the identical actual projected image. -/
theorem sourceIsometry_trace (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (l : SL2Lift (sourceDeck S)) (a : ℝ → ℍ) :
    let := source_lift_discrete S l
    sourceIsometry S hc l '' (OrbitSurface.projection l.group '' range a)=S.project '' range a := by
  dsimp only
  rw [Set.image_image]
  rfl

end WP.V5.Stage1.CoherentLift
