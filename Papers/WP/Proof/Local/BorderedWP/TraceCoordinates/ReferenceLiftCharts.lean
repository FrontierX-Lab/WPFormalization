import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ThreeCuspChart
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeQuotientMonodromy

/-! The original cusp charts on a coherently lifted reference quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Geometry.HyperbolicCusps

lemma lift_action (Γ : Subgroup PSL2) (l : SL2Lift Γ) (a : l.group) (z : ℍ) :
    (l.equivalence a : PSL2) • z = (a : SL(2, ℝ)) • z := by
  rw [←l.projects a]
  rfl

/-- The chosen coherent subgroup is discrete because its actual projection
into the original discrete PSL group is continuous and injective. -/
theorem lift_discrete (Γ : Subgroup PSL2) [DiscreteTopology Γ] (l : SL2Lift Γ) :
    DiscreteTopology l.group := by
  have hc : Continuous l.equivalence := by
    apply Continuous.subtype_mk
    have he : (fun a : l.group => (l.equivalence a : PSL2)) =
        (fun a : l.group => (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2)) :=
      funext fun a => (l.projects a).symm
    change Continuous (fun a : l.group => (l.equivalence a : PSL2))
    rw [he]
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  have he : l.equivalence ⁻¹' ({1} : Set Γ) = ({1} : Set l.group) := by
    ext a
    simp
  have ho := (isOpen_discrete ({1} : Set Γ)).preimage hc
  rw [he] at ho
  exact discreteTopology_of_isOpen_singleton_one ho

/-- Freeness follows from the SAME native effective action. It is never
asserted for the full SL inverse image, which contains -I. -/
theorem lift_free (Γ : Subgroup PSL2) [IsCancelSMul Γ ℍ] (l : SL2Lift Γ) :
    IsCancelSMul l.group ℍ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro a z hz
  apply l.equivalence.injective
  rw [map_one]
  apply IsCancelSMul.eq_one_of_smul (g := l.equivalence a) (x := z)
  change (l.equivalence a : PSL2) • z = z
  rw [lift_action]
  exact hz

/-- Ordinary torsion-freeness, as stated in the source interface, already
suffices for the native action. No stronger noncommutative power-map property
is used. -/
theorem native_free_of_torsionFree (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (hTF : TorsionFree Γ) : IsCancelSMul Γ ℍ := by
  apply WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Γ
  intro a ha
  obtain ⟨m,hm,he⟩ := ha.exists_pow_eq_one
  exact hTF a m hm he

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

abbrev SLQuotient := WP.Geometry.HyperbolicModel.OrbitSurface l.group

/-- The quotient map is fixed by its action on representatives. -/
def liftForward : SLQuotient Γ l → OrbitSurface Γ :=
  WP.Geometry.HyperbolicModel.OrbitSurface.descend l.group (projection Γ) (by
    intro a z
    change projection Γ ((a : SL(2, ℝ)) • z) = projection Γ z
    rw [← lift_action (Deck Γ) l a z]
    exact projection_smul Γ (l.equivalence a) z)

@[simp] theorem liftForward_projection (z : ℍ) :
    liftForward Γ l (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) =
      projection Γ z := rfl

theorem liftForward_bijective : Function.Bijective (liftForward Γ l) := by
  constructor
  · intro x y hxy
    obtain ⟨z, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group x
    obtain ⟨w, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group y
    obtain ⟨a, ha⟩ := (projection_eq_iff Γ z w).mp hxy
    change (a : PSL2) • z = w at ha
    apply (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group z w).mpr
    refine ⟨l.equivalence.symm a, ?_⟩
    change ((l.equivalence.symm a : l.group) : SL(2, ℝ)) • z = w
    rw [← lift_action (Deck Γ) l (l.equivalence.symm a) z]
    simpa only [MulEquiv.apply_symm_apply] using ha
  · intro y
    obtain ⟨z, rfl⟩ := projection_surjective Γ y
    exact ⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z, rfl⟩

def liftEquiv : SLQuotient Γ l ≃ OrbitSurface Γ :=
  Equiv.ofBijective (liftForward Γ l) (liftForward_bijective Γ l)

theorem liftForward_continuous : Continuous (liftForward Γ l) :=
  (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_iff l.group _).mpr
    (continuous_projection Γ)

theorem liftEquiv_symm_continuous : Continuous (liftEquiv Γ l).symm := by
  apply (isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
  have hf : (liftEquiv Γ l).symm ∘ projection Γ =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group := by
    funext z
    apply (liftEquiv Γ l).injective
    exact (liftEquiv Γ l).apply_symm_apply (projection Γ z)
  rw [hf]
  exact WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group

def liftHomeomorph : SLQuotient Γ l ≃ₜ OrbitSurface Γ where
  toEquiv := liftEquiv Γ l
  continuous_toFun := liftForward_continuous Γ l
  continuous_invFun := liftEquiv_symm_continuous Γ l


/-- Each physical cusp class is chosen from the given labelled primitive deck.
The labelling is injective by the exact transported conjugacy characterization. -/
def labelledPrimitive (P : PeripheralSystem Γ 3) (i : Fin 3) :
    primitiveParabolics l.group := by
  let a := l.equivalence.symm (P.generator i)
  have ha : l.equivalence a = P.generator i := l.equivalence.apply_symm_apply _
  refine ⟨a,?_,?_,?_⟩
  · intro he
    exact (P.primitive i).1 (by rw [← ha,he,map_one])
  · apply parabolic_abs_trace
    rw [l.projects,ha]
    exact P.parabolic i
  · intro b m hm he
    exact (P.primitive i).2 (l.equivalence b) m hm (by rw [← map_pow,he,ha])

def labelledCusp (P : PeripheralSystem Γ 3) (i : Fin 3) : ParabolicCuspClass l.group :=
  Quotient.mk _ (labelledPrimitive Γ l P i)

theorem labelledCusp_injective [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : PeripheralSystem Γ 3) : Injective (labelledCusp Γ l P) := by
  intro i j h
  by_contra hne
  apply P.distinct i j hne
  obtain ⟨a,ha⟩ := (parabolicCuspClass_eq_iff l.group
    (labelledPrimitive Γ l P i) (labelledPrimitive Γ l P j)).mp h
  refine ⟨l.equivalence a,?_⟩
  rcases ha with ha | ha
  · left
    have he := congrArg l.equivalence ha
    simpa only [labelledPrimitive,map_mul,map_inv,MulEquiv.apply_symm_apply] using he
  · right
    have he := congrArg l.equivalence ha
    simpa only [labelledPrimitive,map_mul,map_inv,MulEquiv.apply_symm_apply] using he

#print axioms liftHomeomorph
#print axioms labelledCusp_injective

end WP.V5.Local.BorderedWP.TraceCoordinates
