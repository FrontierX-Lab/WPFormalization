import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePuncture

/-! Adding a finite set of points to an open complex submanifold. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open WP.Topology WP.Topology.StandardOrientable WP.ComplexPhaseHomotopy
open _root_.Topology Set Metric
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Capping

variable {M : Type} [TopologicalSpace M]


def nested_complement {A : Set M} {x : M} (hx : x ∉ A) :
    ↥(({⟨x, hx⟩} : Set ↥(Aᶜ))ᶜ) ≃ₜ ↥((insert x A)ᶜ) where
  toFun z := ⟨z.val, fun h => h.elim
    (fun e => z.property (Subtype.ext e)) (fun ha => z.val.property ha)⟩
  invFun z := ⟨⟨z, fun ha => z.property (Or.inr ha)⟩,
    fun he => z.property (Or.inl (congrArg (fun y : ↥(Aᶜ) => y.val) he))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def FiniteBetti (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ j, Module.Finite ℚ (RationalHomology.group Y j)

theorem FiniteBetti.move {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : FiniteBetti X) (e : X ≃ₜ Y) : FiniteBetti Y := by
  intro j
  let _ := h j
  exact (RationalHomology.homotopyEquivIso e.toHomotopyEquiv j).toLinearEquiv.finiteDimensional

theorem fill_points [ChartedSpace ℂ M] [T2Space M] {S : Set M} (hs : S.Finite)
    (hb : FiniteBetti ↥(Sᶜ)) :
    FiniteBetti M ∧ singularEuler M = singularEuler ↥(Sᶜ) + S.ncard := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    let e := (Homeomorph.setCongr (compl_empty (α := M))).trans (Homeomorph.Set.univ M)
    exact ⟨hb.move e, by simpa using (singularEuler_homeomorph e).symm⟩
  | @insert x S hx hs ih =>
    let A := (Sᶜ : Set M)
    let y : A := ⟨x, hx⟩
    let _ : Nonempty A := ⟨y⟩
    let _ : ChartedSpace M A :=
      hs.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.singletonChartedSpace
    let _ := ChartedSpace.comp ℂ M A
    let E := nested_complement hx
    have hf := hb.move E.symm
    obtain ⟨c⟩ := covered_puncture y
    have ha : FiniteBetti A := total_finite c hf
    obtain ⟨hk, hk'⟩ := ih ha
    refine ⟨hk, ?_⟩
    rw [hk', euler_step c hf, singularEuler_homeomorph E, Set.ncard_insert_of_notMem hx hs]
    omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Capping
